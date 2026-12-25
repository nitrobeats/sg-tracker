// Finds the trees on a golf course, off the main thread. Loaded only when a course needs it.
// 1. USGS laser scans (3DEP, public domain): height of the treetops minus height of the ground.
// 2. Where there is no scan: USGS aerial photo (NAIP, public domain) with a small model trained on the laser heights.
// Everything downloaded is dropped when the worker ends. Only the tree outlines go back to the app.
// laz-perf (Apache-2.0, github.com/hobuinc/laz-perf) unpacks the laser points.
'use strict';
const EPT='https://usgs-lidar-public.s3.us-west-2.amazonaws.com/',NAIP='https://imagery.nationalmap.gov/arcgis/rest/services/USGSNAIPPlus/ImageServer/exportImage';
const RE=6378137,CELL=2,REACH=95,TALL=4,MAXB=26e6,GOOD=.94,RAD=Math.PI/180;
const say=(t,p)=>postMessage({t:'info',text:t,p});
async function get(u,kind,tries=3){let e;for(let i=0;i<tries;i++){try{const c=new AbortController(),tm=setTimeout(()=>c.abort(),60000);
    try{const r=await fetch(u,{signal:c.signal});if(r.ok)return await r[kind]();e=new Error('HTTP '+r.status);if(r.status===404||r.status===403)break}finally{clearTimeout(tm)}}catch(x){e=x}
  await new Promise(r=>setTimeout(r,600*(i+1)))}throw e}
async function pool(list,n,fn){const q=[...list];await Promise.all([...Array(n)].map(async()=>{while(q.length)await fn(q.shift())}))}

// ---- the course grid: 2-yard cells in the course's own frame (yards east and north of lat0, lon0) ----
function makeGrid(c){
  const cz=Math.cos(c.lat0*RAD),hulls=c.holes.map(h=>hull([...h.line,h.pin]));
  const all=hulls.flat(),x0=Math.floor(Math.min(...all.map(p=>p[0]))-REACH),y0=Math.floor(Math.min(...all.map(p=>p[1]))-REACH),
    W=Math.ceil((Math.max(...all.map(p=>p[0]))+REACH-x0)/CELL),H=Math.ceil((Math.max(...all.map(p=>p[1]))+REACH-y0)/CELL),n=W*H;
  const G={c,cz,x0,y0,W,H,n,
    // web map metres -> course yards
    toC:(X,Y)=>[(X/RE/RAD-c.lon0)*111320*cz/.9144,(Math.atan(Math.sinh(Y/RE))/RAD-c.lat0)*110574/.9144],
    toM:(x,y)=>[(c.lon0+x*.9144/(111320*cz))*RAD*RE,Math.log(Math.tan(Math.PI/4+(c.lat0+y*.9144/110574)*RAD/2))*RE]};
  // ground worth knowing about: inside a hole's bend, or within 95 yards of its line
  const m=G.near=new Uint8Array(n);
  for(const h of hulls){const xs=h.map(p=>p[0]),ys=h.map(p=>p[1]),i0=Math.max(0,Math.floor((Math.min(...xs)-REACH-x0)/CELL)),i1=Math.min(W,Math.ceil((Math.max(...xs)+REACH-x0)/CELL)),j0=Math.max(0,Math.floor((Math.min(...ys)-REACH-y0)/CELL)),j1=Math.min(H,Math.ceil((Math.max(...ys)+REACH-y0)/CELL));
    for(let j=j0;j<j1;j++)for(let i=i0;i<i1;i++){const k=j*W+i;if(m[k])continue;const x=x0+(i+.5)*CELL,y=y0+(j+.5)*CELL;if(inPoly(x,y,h)||toLine(x,y,h)<REACH)m[k]=1}}
  // summed so a map tile can be checked in one step
  const S=G.sum=new Uint32Array((W+1)*(H+1));for(let j=0;j<H;j++){let s=0;for(let i=0;i<W;i++){s+=m[j*W+i];S[(j+1)*(W+1)+i+1]=S[j*(W+1)+i+1]+s}}
  G.total=S[S.length-1];return G}
function hull(pts){const p=[...pts].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);if(p.length<3)return p;const cr=(o,a,b)=>(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]),lo=[],up=[];
  for(const q of p){while(lo.length>1&&cr(lo.at(-2),lo.at(-1),q)<=0)lo.pop();lo.push(q)}for(const q of p.reverse()){while(up.length>1&&cr(up.at(-2),up.at(-1),q)<=0)up.pop();up.push(q)}return[...lo.slice(0,-1),...up.slice(0,-1)]}
function inPoly(x,y,p){let c=false;for(let i=0,j=p.length-1;i<p.length;j=i++){const[xi,yi]=p[i],[xj,yj]=p[j];if((yi>y)!==(yj>y)&&x<(xj-xi)*(y-yi)/(yj-yi)+xi)c=!c}return c}
function toLine(x,y,p){let m=1e9;for(let i=0;i<p.length;i++){const[a,b]=p[i],[c,d]=p[(i+1)%p.length],l=(c-a)**2+(d-b)**2||1,t=Math.max(0,Math.min(1,((x-a)*(c-a)+(y-b)*(d-b))/l));m=Math.min(m,Math.hypot(x-a-t*(c-a),y-b-t*(d-b)))}return m}
// how many wanted cells lie in a web-map box
function boxCells(G,X0,Y0,X1,Y1,S=G.sum){const a=G.toC(X0,Y0),b=G.toC(X1,Y1),cl=(v,h)=>Math.max(0,Math.min(h,v)),i0=cl(Math.floor((a[0]-G.x0)/CELL),G.W),i1=cl(Math.ceil((b[0]-G.x0)/CELL),G.W),j0=cl(Math.floor((a[1]-G.y0)/CELL),G.H),j1=cl(Math.ceil((b[1]-G.y0)/CELL),G.H),w=G.W+1;
  return S[j1*w+i1]-S[j0*w+i1]-S[j1*w+i0]+S[j0*w+i0]}
// fill polygons (course yards) into a grid
function paint(G,polys,m,cell=CELL,X0=G.x0,Y0=G.y0,W=G.W,H=G.H,tr){for(const p0 of polys||[]){const pl=(tr?p0.map(tr):p0).map(([x,y])=>[(x-X0)/cell,(y-Y0)/cell]);if(pl.length<3)continue;let b0=1e9,b1=-1e9;for(const p of pl){b0=Math.min(b0,p[1]);b1=Math.max(b1,p[1])}
    for(let j=Math.max(0,Math.floor(b0));j<Math.min(H,Math.ceil(b1));j++){const y=j+.5,X=[];for(let i=0,k=pl.length-1;i<pl.length;k=i++)if((pl[i][1]>y)!==(pl[k][1]>y))X.push((pl[k][0]-pl[i][0])*(y-pl[i][1])/(pl[k][1]-pl[i][1])+pl[i][0]);X.sort((a,b)=>a-b);
      for(let q=0;q+1<X.length;q+=2){const a=Math.max(0,Math.ceil(X[q]-.5)),b=Math.min(W,Math.ceil(X[q+1]-.5));if(b>a)m.fill(1,j*W+a,j*W+b)}}}return m}

// ---- laser ----
async function laser(G){
  const all=await get('scans.json','json'),a=G.toM(G.x0,G.y0),b=G.toM(G.x0+G.W*CELL,G.y0+G.H*CELL);
  const cand=all.filter(s=>s[2]*100<b[0]&&s[4]*100>a[0]&&s[3]*100<b[1]&&s[5]*100>a[1]).sort((p,q)=>q[1]-p[1]);
  if(!cand.length)return null;
  const tree=new Uint8Array(G.n),seen=new Uint8Array(G.n);let LP=null,got=0,bytes=0,year=null,err='';
  for(const s of cand.slice(0,14)){
    let r;try{r=await plan(G,s[0],seen)}catch(e){err=err||String(e&&e.message||e);continue}
    if(r.gain<.05*G.total)continue;
    if(!LP){importScripts('laz-perf.js');LP=await(self.createLazPerf||self.Module)({locateFile:f=>'laz-perf.wasm'})}
    const o=await read(G,LP,s[0],r.tiles,got);if(!o)continue;if(o.broke){err=err||'scan broke off';continue}bytes+=o.bytes;
    let add=0;for(let k=0;k<G.n;k++)if(o.seen[k]&&!seen[k]){seen[k]=1;tree[k]=o.tree[k];if(G.near[k])add++}
    if(add>.04*G.total){got+=add;year=year?Math.min(year,o.year||s[1]||year):o.year||s[1]||null}
    if(got>=GOOD*G.total||bytes>MAXB)break}
  return{tree,seen,share:got/G.total,year,bytes,err:got<GOOD*G.total?err:''}}
// which tiles of a scan cover the course, and how deep to go for a point in most cells
async function plan(G,name,done){
  const J=await get(EPT+name+'/ept.json','json'),b=J.bounds,S=b[3]-b[0],hier={};if(J.dataType!=='laszip')throw new Error('format');
  const load=async k=>Object.assign(hier,await get(EPT+name+'/ept-hierarchy/'+k+'.json','json'));await load('0-0-0-0');
  const left=new Uint32Array((G.W+1)*(G.H+1));for(let j=0;j<G.H;j++){let s=0;for(let i=0;i<G.W;i++){const k=j*G.W+i;s+=G.near[k]&&!done[k]?1:0;left[(j+1)*(G.W+1)+i+1]=left[j*(G.W+1)+i+1]+s}}
  let lev=[[0,0,0,0]],tiles=[],pts=0,pts0=0,gain=0;
  for(let d=0;lev.length&&d<=12;d++){const s=S/2**d,cur=[];
    for(const[,x,y,z]of lev){const X=b[0]+x*s,Y=b[1]+y*s,n=boxCells(G,X,Y,X+s,Y+s,left);if(!n)continue;const k=d+'-'+x+'-'+y+'-'+z;if(hier[k]===undefined)continue;cur.push([k,x,y,z,n])}
    await pool(cur.filter(q=>hier[q[0]]===-1),8,q=>load(q[0]));
    let add=0;const area=new Map();for(const q of cur){const c=hier[q[0]];if(c>0){add+=c;area.set(q[1]+','+q[2],q[4])}}
    // once tiles are about the size of a hole, they show how much of the course the scan really covers
    if(s>=250||!gain)gain=[...area.values()].reduce((p,c)=>p+c,0)||(s>=250?0:gain);
    if((pts0+add)*10>MAXB&&pts/G.total>.15)break;pts0+=add;
    tiles.push(...cur.filter(q=>hier[q[0]]>0).map(q=>q[0]));
    // points in tiles that also cover ground off the course don't count toward the density wanted
    pts+=[...cur].reduce((p,q)=>{const full=(s/.9144*G.cz/CELL)**2;return p+Math.max(0,hier[q[0]])*Math.min(1,q[4]/full)},0);
    if(pts/G.total>.6)break;
    lev=cur.flatMap(([,x,y,z])=>[0,1,2,3,4,5,6,7].map(o=>[0,2*x+(o&1),2*y+(o>>1&1),2*z+(o>>2)]))}
  return{tiles,gain}}
async function read(G,LP,name,tiles,got){
  const n=G.n,top=new Float32Array(n).fill(-1e9),gnd=new Float32Array(n).fill(1e9),bld=new Uint8Array(n);let bytes=0,done=0,ng=0,np=0,fail=0;const yrs=[];
  await pool(tiles,6,async k=>{let buf;try{buf=new Uint8Array(await get(EPT+name+'/ept-data/'+k+'.laz','arrayBuffer'))}catch(e){fail++;return}bytes+=buf.length;
    const dv=new DataView(buf.buffer),fmt=dv.getUint8(104)&63,sc=[131,139,147].map(o=>dv.getFloat64(o,true)),of=[155,163,171].map(o=>dv.getFloat64(o,true)),co=fmt>5?16:15,go=fmt>5?22:20;
    const s=LP._malloc(buf.length);LP.HEAPU8.set(buf,s);const z=new LP.LASZip();z.open(s,buf.length);const L=z.getPointLength(),N=z.getCount(),p=LP._malloc(L);
    const X0=of[0],w=G.W,cx=.9144,c=G.c,kx=1/RE/RAD*111320*G.cz/cx;let lastY=1e99,y=0;
    for(let i=0;i<N;i++){z.getPoint(p);const cl=fmt>5?LP.HEAPU8[p+co]:LP.HEAPU8[p+co]&31;if(cl===7||cl===18||cl===12&&fmt>5)continue;
      const h=new DataView(LP.HEAPU8.buffer,p,L);const X=h.getInt32(0,true)*sc[0]+X0,yi=h.getInt32(4,true);
      if(yi!==lastY){lastY=yi;y=(Math.atan(Math.sinh((yi*sc[1]+of[1])/RE))/RAD-c.lat0)*110574/cx}
      const x=X*kx-c.lon0*111320*G.cz/cx,a=Math.floor((x-G.x0)/CELL),b=Math.floor((y-G.y0)/CELL);if(a<0||b<0||a>=w||b>=G.H)continue;
      const q=b*w+a,Z=h.getInt32(8,true)*sc[2]+of[2];np++;
      if(cl===2||cl===9){if(Z<gnd[q])gnd[q]=Z;ng++}else if(cl===6||cl===17||cl===14||cl===15||cl===13){bld[q]=1;continue}
      if(Z>top[q])top[q]=Z;
      if(i===0&&(fmt>5||fmt===1||fmt===3)){const t=h.getFloat64(go,true);if(t>1e7)yrs.push(1980+(t+1e9)/31557600)}}
    z.delete();LP._free(p);LP._free(s);done++;say(`Measuring tree heights… ${Math.round(done/tiles.length*100)}%`,done/tiles.length)});
  if(fail>tiles.length*.04)return{broke:true};
  if(!np||ng<np*.02)return null; // no ground marked
  // ground under the trees: the nearest ground point, up to 60 yards away
  const has=new Uint8Array(n);let q=[];for(let k=0;k<n;k++)if(gnd[k]<1e8){has[k]=1;q.push(k)}
  for(let r=0;r<30&&q.length;r++){const nx=[];for(const k of q){const i=k%G.W;for(const[ok,m]of[[i>0,k-1],[i<G.W-1,k+1],[k>=G.W,k-G.W],[k<n-G.W,k+G.W]])if(ok&&!has[m]){has[m]=1;gnd[m]=gnd[k];nx.push(m)}}q=nx}
  // a few old scans carry heights in feet: no wood averages over 45 metres tall
  const hs=[];for(let k=0;k<n;k+=7)if(top[k]>-1e8&&has[k]){const h=top[k]-gnd[k];if(h>TALL&&h<250)hs.push(h)}hs.sort((a,b)=>a-b);const u=hs.length>50&&hs[Math.floor(hs.length*.9)]>45?.3048:1;
  const v=new Int8Array(n).fill(-1);for(let k=0;k<n;k++)if(bld[k])v[k]=0;else if(top[k]>-1e8&&has[k]){const h=(top[k]-gnd[k])*u;v[k]=h>TALL&&h<75?1:0}
  // cells no point landed in take the majority around them, so thin spots fill but rivers and ponds stay open
  for(let r=0;r<2;r++){const o=v.slice();for(let j=1;j<G.H-1;j++)for(let i=1;i<G.W-1;i++){const k=j*G.W+i;if(o[k]>=0)continue;let a=0,b=0;for(let y=-1;y<=1;y++)for(let x=-1;x<=1;x++){const t=o[k+y*G.W+x];if(t>=0){b++;a+=t}}if(b>=3)v[k]=a*2>b?1:0}}
  const seen=new Uint8Array(n),R=4;{const I=integral(v,G.W,G.H,t=>t>=0?1:0);for(let k=0;k<n;k++)seen[k]=box(I,G.W,G.H,k,R)>0?1:0}
  yrs.sort((a,b)=>a-b);return{tree:smooth(v,G.W,G.H,1,t=>t===1?1:0),seen,bytes,year:yrs.length?Math.floor(yrs[yrs.length>>1]):null}}
function integral(v,W,H,f){const S=new Float64Array((W+1)*(H+1));for(let j=0;j<H;j++){let s=0;for(let i=0;i<W;i++){s+=f(v[j*W+i]);S[(j+1)*(W+1)+i+1]=S[j*(W+1)+i+1]+s}}return S}
function box(S,W,H,k,r){const i=k%W,j=(k-i)/W,a=Math.max(0,i-r),b=Math.min(W,i+r+1),c=Math.max(0,j-r),d=Math.min(H,j+r+1),w=W+1;return(S[d*w+b]-S[c*w+b]-S[d*w+a]+S[c*w+a])/((b-a)*(d-c))}
function smooth(v,W,H,r,f){const S=integral(v,W,H,f),o=new Uint8Array(W*H);for(let k=0;k<o.length;k++)o[k]=box(S,W,H,k,r)>.5?1:0;return o}

// ---- photo ----
async function photo(G){
  if(typeof OffscreenCanvas==='undefined'||typeof createImageBitmap==='undefined')throw new Error('no canvas');
  const model=await get('tree-model.json','json');say('Looking for trees in the aerial photo…',0);
  const A=G.toM(G.x0,G.y0),Bm=G.toM(G.x0+G.W*CELL,G.y0+G.H*CELL),k=.9144/G.cz;let W=Math.round((Bm[0]-A[0])/k),H=Math.round((Bm[1]-A[1])/k);
  if(W>4000||H>4000)throw new Error('course too big for one photo');
  const u=`${NAIP}?bbox=${A[0]},${A[1]},${Bm[0]},${Bm[1]}&bboxSR=3857&imageSR=3857&size=${W},${H}&bandIds=3,0,1&format=jpg&f=image`;
  const bl=await get(u,'blob',4);if(!/^image/.test(bl.type))throw new Error('no photo');
  const im=await createImageBitmap(bl,{colorSpaceConversion:'none'}),cx=new OffscreenCanvas(W,H).getContext('2d',{willReadFrequently:true});cx.drawImage(im,0,0,W,H);const d=cx.getImageData(0,0,W,H).data;im.close&&im.close();
  // what this course's own fairways and greens look like in this photo; trees are judged against that
  const gm=new Uint8Array(W*H);paint(G,[...G.c.f.fairway,...G.c.f.green],gm,1,0,0,W,H,([x,y])=>{const m=G.toM(x,y);return[(m[0]-A[0])/k,H-(m[1]-A[1])/k]});
  const n=W*H,Y=new Float32Array(n),N=new Float32Array(n),nd=new Float32Array(n),rg=new Float32Array(n);let ref=0,blank=0;
  for(let i=0,j=0;i<n;i++,j+=4){const a=d[j],r=d[j+1],g=d[j+2];N[i]=a;Y[i]=(r+g)/2;nd[i]=(a-r)/(a+r+1);rg[i]=(g-r)/(g+r+1);ref+=gm[i];if(a+r+g<12||a+r+g>755)blank++}
  if(ref<2500)throw new Error('no fairways to compare with');if(blank>.3*n)throw new Error('photo is blank here');
  const med=v=>{const o=new Float32Array(ref);let q=0;for(let i=0;i<n;i++)if(gm[i])o[q++]=v[i];o.sort();return o[ref>>1]};
  const y0=Math.max(1,med(Y)),n0=Math.max(1,med(N)),d0=med(nd),r0=med(rg),w2=Math.ceil(W/2),h2=Math.ceil(H/2),m2=w2*h2,F=[],W1=W+1,I=new Float64Array(W1*(H+1)),J=new Float64Array(W1*(H+1));
  const integ=(v,A,f)=>{for(let y=0;y<H;y++){let s=0;for(let x=0;x<W;x++){s+=f?f(v[y*W+x]):v[y*W+x];A[(y+1)*W1+x+1]=A[y*W1+x+1]+s}}},cl=(v,h)=>v<0?0:v>h?h:v;
  const mk=(A,r,sub,div)=>{const o=new Float32Array(m2);for(let j=0;j<h2;j++){const y=2*j,a=cl(y-r,H),b=cl(y+r+1,H);for(let i=0;i<w2;i++){const x=2*i,c=cl(x-r,W),e=cl(x+r+1,W);o[j*w2+i]=((A[b*W1+e]-A[a*W1+e]-A[b*W1+c]+A[a*W1+c])/((b-a)*(e-c))-sub)/div}}return o};
  const sd=(r,div)=>{const a=mk(I,r,0,1),b=mk(J,r,0,1);for(let i=0;i<m2;i++)b[i]=Math.sqrt(Math.max(0,b[i]-a[i]*a[i]))/div;return b},sq=x=>x*x;
  integ(Y,I);integ(Y,J,sq);F[0]=sd(1,y0);F[1]=sd(4,y0);F[2]=sd(10,y0);F[11]=mk(I,1,0,y0);F[12]=mk(I,4,0,y0);F[13]=mk(I,12,0,y0);
  integ(N,I);integ(N,J,sq);F[3]=sd(1,n0);F[4]=sd(4,n0);F[14]=mk(I,4,0,n0);F[15]=mk(I,12,0,n0);
  integ(nd,I);integ(nd,J,sq);F[5]=sd(4,1);F[6]=mk(I,1,d0,1);F[7]=mk(I,4,d0,1);F[8]=mk(I,12,d0,1);
  integ(rg,I);F[9]=mk(I,2,r0,1);F[10]=mk(I,8,r0,1);integ(Y,I,v=>v<.55*y0?1:0);F[16]=mk(I,8,0,1);say('Looking for trees in the aerial photo…',.5);
  const s=new Float32Array(m2).fill(model.b);
  for(const t of model.t){const f=Int32Array.from(t,q=>q[0]),v=Float64Array.from(t,q=>q[1]),l=Int32Array.from(t,q=>q[2]||0),r=Int32Array.from(t,q=>q[3]||0);for(let i=0;i<m2;i++){let q=0;while(f[q]>=0)q=F[f[q]][i]<=v[q]?l[q]:r[q];s[i]+=v[q]}}
  for(let i=0;i<m2;i++)s[i]=1/(1+Math.exp(-s[i]));const P=integral(s,w2,h2,t=>t),tree=new Uint8Array(G.n);
  // 0.7 rather than 0.5: missing a tree is better than putting one on open ground
  for(let j=0;j<G.H;j++)for(let i=0;i<G.W;i++){const m=G.toM(G.x0+(i+.5)*CELL,G.y0+(j+.5)*CELL),a=Math.floor((m[0]-A[0])/k/2),b=Math.floor((H-(m[1]-A[1])/k)/2);if(a>=0&&b>=0&&a<w2&&b<h2&&box(P,w2,h2,b*w2+a,1)>.7)tree[j*G.W+i]=1}
  return{tree,bytes:bl.size}}

// ---- cells to outlines: 64-yard blocks, so no outline needs a hole in it and each is quick to look up ----
function outlines(G,t){
  const{W,H}=G,out=[];
  const block=(x0,y0,s)=>{const x1=Math.min(W,x0+s),y1=Math.min(H,y0+s),w=x1-x0,h=y1-y0;if(w<1||h<1)return;const lab=new Int32Array(w*h),at=(i,j)=>i>=0&&j>=0&&i<w&&j<h&&t[(y0+j)*W+x0+i]===1;
    let id=0,hole=false;const comps=[];
    for(let j=0;j<h;j++)for(let i=0;i<w;i++)if(at(i,j)&&!lab[j*w+i]){id++;const q=[[i,j]];lab[j*w+i]=id;for(let a=0;a<q.length;a++){const[x,y]=q[a];for(const[u,v]of[[x+1,y],[x-1,y],[x,y+1],[x,y-1]])if(at(u,v)&&!lab[v*w+u]){lab[v*w+u]=id;q.push([u,v])}}comps.push([id,q.length,i,j])}
    // open cells the edge of the block can't reach are a clearing inside the trees
    const o=new Uint8Array(w*h),q=[];for(let j=0;j<h;j++)for(let i=0;i<w;i++)if((i===0||j===0||i===w-1||j===h-1)&&!at(i,j)){o[j*w+i]=1;q.push([i,j])}
    for(let a=0;a<q.length;a++){const[x,y]=q[a];for(let v=-1;v<=1;v++)for(let u=-1;u<=1;u++){const i=x+u,j=y+v;if(i>=0&&j>=0&&i<w&&j<h&&!at(i,j)&&!o[j*w+i]){o[j*w+i]=1;q.push([i,j])}}}
    for(let k=0;k<w*h&&!hole;k++)if(!lab[k]&&!o[k])hole=true;
    if(hole&&s>2){const m=s>>1;block(x0,y0,m);block(x0+m,y0,m);block(x0,y0+m,m);block(x0+m,y0+m,m);return}
    for(const[c,size,i,j]of comps){if(s===32&&size<3)continue;
      // walk the edge with the trees on the left, from the lowest-left corner
      const is=(a,b)=>a>=0&&b>=0&&a<w&&b<h&&lab[b*w+a]===c,p=[];let x=i,y=j,dx=1,dy=0,g=0;
      do{p.push([x,y]);x+=dx;y+=dy;
        // cells ahead-left and ahead-right of the corner just reached
        const L=[x+(dx-dy-1)/2,y+(dy+dx-1)/2],Rr=[x+(dx+dy-1)/2,y+(dy-dx-1)/2];
        if(is(Rr[0],Rr[1])&&is(L[0],L[1]))[dx,dy]=[dy,-dx];else if(!is(L[0],L[1]))[dx,dy]=[-dy,dx]}while((x!==i||y!==j||dx!==1||dy!==0)&&++g<9000);
      const e=(a)=>a===0||a===w?1:0,f=b=>b===0||b===h?1:0,far=p.reduce((m,q,k)=>Math.hypot(q[0]-i,q[1]-j)>Math.hypot(p[m][0]-i,p[m][1]-j)?k:m,0);
      const r=[...rdp(p.slice(0,far+1)).slice(0,-1),...rdp([...p.slice(far),p[0]]).slice(0,-1)];
      if(r.length>2)out.push(r.map(([a,b])=>[x0+a,y0+b]))}};
  for(let y=0;y<H;y+=32)for(let x=0;x<W;x+=32)block(x,y,32);return out}
function rdp(p){if(p.length<3)return p;const a=p[0],b=p.at(-1),dx=b[0]-a[0],dy=b[1]-a[1],L=Math.hypot(dx,dy);let m=0,x=0;for(let i=1;i<p.length-1;i++){const d=L>1e-9?Math.abs(dy*p[i][0]-dx*p[i][1]+b[0]*a[1]-b[1]*a[0])/L:Math.hypot(p[i][0]-a[0],p[i][1]-a[1]);if(d>m){m=d;x=i}}
  return m>.75?[...rdp(p.slice(0,x+1)).slice(0,-1),...rdp(p.slice(x))]:[a,b]}

// outlines as text, about 3 characters a point: steps in cells from the point before, in base 90 (the app unpacks it the same way)
function pack(ps){const ch=v=>String.fromCharCode(v<57?35+v:36+v);let px=0,py=0,o='';const num=v=>{const u=v<0?-2*v-1:2*v;o+=u<80?ch(u):ch(80+Math.floor(u/8100))+ch(Math.floor(u/90)%90)+ch(u%90)};
  for(const p of ps){num(p.length);for(const[x,y]of p){num(x-px);num(y-py);px=x;py=y}}return o}
async function main(c){
  const G=makeGrid(c);say('Finding the trees…',0);let L=null,P=null,why='';
  try{L=await laser(G);why=L&&L.err||''}catch(e){why=String(e&&e.message||e)}
  // a scan that broke off is worth another go later, before settling for the photo
  if(why&&(c.tries||0)<2)throw new Error('net '+why);
  if(!L||L.share<GOOD){try{P=await photo(G)}catch(e){why+=' '+String(e&&e.message||e)}}
  if(!P&&(!L||L.share<.6))throw new Error(why?'net '+why:'no height scan or photo here');
  const t=new Uint8Array(G.n);for(let k=0;k<G.n;k++)t[k]=G.near[k]&&(L&&L.seen[k]?L.tree[k]:P?P.tree[k]:0)?1:0;
  const share=L?L.share:0,open=new Uint8Array(G.n);
  // how much of each wood already on the map the laser agrees with
  const agree=(c.f.wood||[]).map(pl=>{let a=0,b=0;const xs=pl.map(p=>p[0]),ys=pl.map(p=>p[1]),i0=Math.max(0,Math.floor((Math.min(...xs)-G.x0)/CELL)),i1=Math.min(G.W,Math.ceil((Math.max(...xs)-G.x0)/CELL)),j0=Math.max(0,Math.floor((Math.min(...ys)-G.y0)/CELL)),j1=Math.min(G.H,Math.ceil((Math.max(...ys)-G.y0)/CELL));
    for(let j=j0;j<j1;j++)for(let i=i0;i<i1;i++){const k=j*G.W+i;if(L&&L.seen[k]&&G.near[k]&&inPoly(G.x0+(i+.5)*CELL,G.y0+(j+.5)*CELL,pl)){b++;a+=L.tree[k]}}return b?+(a/b).toFixed(2):null});
  // never on a mapped fairway, green, tee, bunker or water
  for(const q of['fairway','green','tee','bunker','water'])paint(G,c.f[q],open);let nt=0;for(let k=0;k<G.n;k++){if(open[k])t[k]=0;nt+=t[k]}
  if(nt>.97*G.total)throw new Error('everything looked like trees');
  postMessage({t:'done',trees:{x:G.x0,y:G.y0,p:pack(outlines(G,t))},agree,src:share>=GOOD?'laser':P&&share>.04?'both':P?'photo':'laser',share:+share.toFixed(2),year:L&&share>.04?L.year:null,mb:+(((L?L.bytes:0)+(P?P.bytes:0))/1e6).toFixed(1),cover:+(nt/G.total).toFixed(2)})}
onmessage=e=>main(e.data).catch(x=>postMessage({t:'fail',why:String(x&&x.message||x)}));
