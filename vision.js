// Finds the paddle head and follows it. No libraries.
// A pose H is a 3x3 matrix from template units (X=(x-500)/500, Y=(y-700)/500 of the 1000x1440 picture) to frame pixels.
(function(root){
const mul=(a,b)=>{const o=new Array(9);for(let r=0;r<3;r++)for(let c=0;c<3;c++)o[r*3+c]=a[r*3]*b[c]+a[r*3+1]*b[3+c]+a[r*3+2]*b[6+c];return o};
const inv=m=>{const[a,b,c,d,e,f,g,h,i]=m,A=e*i-f*h,B=f*g-d*i,C=d*h-e*g,t=1/(a*A+b*B+c*C);return[A*t,(c*h-b*i)*t,(b*f-c*e)*t,B*t,(a*i-c*g)*t,(c*d-a*f)*t,C*t,(b*g-a*h)*t,(a*e-b*d)*t]};
const app=(H,x,y)=>{const w=H[6]*x+H[7]*y+H[8];return[(H[0]*x+H[1]*y+H[2])/w,(H[3]*x+H[4]*y+H[5])/w]};
const BX=[-.79,.81],BY=[-1.2,1.18]; // window matched against the drawing: all of it is wood, so the background never matters
// paddle head outline in template units
const HW=.858,HCX=.002,HCY=-.02,HH=1.225;
function blur3(a,w,h){const t=new Float32Array(a.length),o=new Float32Array(a.length);
  for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=y*w+x;t[i]=(a[x?i-1:i]+2*a[i]+a[x<w-1?i+1:i])/4}
  for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=y*w+x;o[i]=(t[y?i-w:i]+2*t[i]+t[y<h-1?i+w:i])/4}return o}
function norm(a,w,h){ // remove slow shading, then zero mean and unit length
  const n=w*h,I=new Float64Array((w+1)*(h+1)),r=Math.round(w*.2),o=new Float32Array(n);
  for(let y=0;y<h;y++){let s=0;for(let x=0;x<w;x++){s+=a[y*w+x];I[(y+1)*(w+1)+x+1]=I[y*(w+1)+x+1]+s}}
  let m=0;for(let y=0;y<h;y++)for(let x=0;x<w;x++){const x0=Math.max(0,x-r),x1=Math.min(w,x+r+1),y0=Math.max(0,y-r),y1=Math.min(h,y+r+1);
    const v=a[y*w+x]-(I[y1*(w+1)+x1]-I[y0*(w+1)+x1]-I[y1*(w+1)+x0]+I[y0*(w+1)+x0])/((x1-x0)*(y1-y0));o[y*w+x]=v;m+=v}
  m/=n;let s=0;for(let i=0;i<n;i++){o[i]-=m;s+=o[i]*o[i]}o.raw=Math.sqrt(s/n);s=1/(Math.sqrt(s)||1);for(let i=0;i<n;i++)o[i]*=s;return o}
function solve8(A,b){A=A.map((r,i)=>[...r,b[i]]);for(let i=0;i<8;i++){let p=i;for(let j=i+1;j<8;j++)if(Math.abs(A[j][i])>Math.abs(A[p][i]))p=j;[A[i],A[p]]=[A[p],A[i]];
  for(let j=0;j<8;j++)if(j!==i){const f=A[j][i]/A[i][i];for(let k=i;k<9;k++)A[j][k]-=f*A[i][k]}}return A.map((r,i)=>r[8]/r[i])}
function moments(p,w){let x=0,y=0,X=0,Y=0,Z=0;const n=p.length;for(const i of p){const a=i%w,b=(i/w)|0;x+=a;y+=b;X+=a*a;Y+=b*b;Z+=a*b}x/=n;y/=n;X=X/n-x*x;Y=Y/n-y*y;Z=Z/n-x*y;
  const D=Math.sqrt((X-Y)**2/4+Z*Z),m=(X+Y)/2;return{x,y,l:Math.sqrt(m+D),s:Math.sqrt(Math.max(.01,m-D)),a:.5*Math.atan2(2*Z,X-Y)}}
function rank(g,w,h,r,s){ // square max (s=1) or min (s=-1) filter
  const t=new Float32Array(g.length),o=new Float32Array(g.length);
  for(let y=0;y<h;y++)for(let x=0;x<w;x++){let m=-1e9;for(let u=Math.max(0,x-r),e=Math.min(w-1,x+r);u<=e;u++){const v=g[y*w+u]*s;if(v>m)m=v}t[y*w+x]=m}
  for(let y=0;y<h;y++){const a=Math.max(0,y-r),e=Math.min(h-1,y+r);for(let x=0;x<w;x++){let m=-1e9;for(let v=a;v<=e;v++){const q=t[v*w+x];if(q>m)m=q}o[y*w+x]=m*s}}return o}
class Tracker{
  // art: grayscale picture of the drawing, 1000/4 x 1440/4, dark lines on white
  constructor(art,aw,ah){this.L=[[22,33],[52,78]].map(([w,h])=>this.level(art,aw,ah,w,h));this.H=null;this.score=0;this.miss=0;
    const m=new Uint8Array(aw*ah);for(let i=0;i<m.length;i++)if(art[i]<128){const x=i%aw,y=(i/aw)|0;for(let v=-6;v<=6;v++)for(let u=-6;u<=6;u++)if(u*u+v*v<37&&x+u>=0&&y+v>=0&&x+u<aw&&y+v<ah)m[(y+v)*aw+x+u]=1}
    const p=[];for(let i=0;i<m.length;i++)if(m[i])p.push(i);const k=1000/aw/500;this.M=moments(p,aw);const M=this.M;M.x=(M.x-aw/2)*k;M.y=(M.y-.7*aw)*k;M.l*=k;M.s*=k}
  figures(){ // second route: a clump of thin dark lines with the dancer's proportions, whatever lies behind the wood
    const out=[];this.P.slice(0,3).forEach(({g,w,h},lv)=>{const sc=1<<lv,r=4,mx=rank(g,w,h,r,1),cl=rank(mx,w,h,r,-1),n=w*h,b=new Float32Array(n);
      for(const t of[.1,.2]){for(let i=0;i<n;i++)b[i]=cl[i]-g[i]>Math.max(5,cl[i]*t)?1:0;
        for(const q of[1,2,3]){const d=rank(b,w,h,q,1),seen=new Uint8Array(n),st=[];
          for(let s=0;s<n;s++)if(d[s]&&!seen[s]){const c=[];st.push(s);seen[s]=1;while(st.length){const i=st.pop(),x=i%w;c.push(i);for(const j of[x?i-1:-1,x<w-1?i+1:-1,i-w,i+w])if(j>=0&&j<n&&d[j]&&!seen[j]){seen[j]=1;st.push(j)}}
            if(c.length<220||c.length>n*.3)continue;const m=moments(c,w),as=m.l/m.s;if(as<1.5||as>4.2||m.l<11)continue;
            for(const f of[0,Math.PI]){const k=m.l/this.M.l,a=m.a-this.M.a+f,C=Math.cos(a)*k,S=Math.sin(a)*k,X=this.M.x,Y=this.M.y;
              out.push([C*sc,-S*sc,(m.x+.5-C*X+S*Y)*sc,S*sc,C*sc,(m.y+.5-S*X-C*Y)*sc,0,0,1])}}}}});return out}
  level(art,aw,ah,w,h){
    const a=new Float32Array(w*h),dx=(BX[1]-BX[0])/w,dy=(BY[1]-BY[0])/h,k=aw/1000;
    for(let y=0;y<h;y++)for(let x=0;x<w;x++){ // area average
      const x0=((BX[0]+x*dx)*500+500)*k,y0=((BY[0]+y*dy)*500+700)*k,x1=x0+dx*500*k,y1=y0+dy*500*k;let s=0,n=0;
      for(let v=Math.floor(y0);v<y1;v++)for(let u=Math.floor(x0);u<x1;u++){s+=art[Math.min(ah-1,Math.max(0,v))*aw+u];n++}a[y*w+x]=s/n}
    const T=norm(blur3(a,w,h),w,h),n=w*h,X=new Float32Array(n),Y=new Float32Array(n),J=Array.from({length:8},()=>new Float32Array(n));
    for(let y=0;y<h;y++)for(let x=0;x<w;x++){const i=y*w+x,u=X[i]=BX[0]+(x+.5)*dx,v=Y[i]=BY[0]+(y+.5)*dy;
      const gx=(T[x<w-1?i+1:i]-T[x?i-1:i])/(2*dx),gy=(T[y<h-1?i+w:i]-T[y?i-w:i])/(2*dy);
      [gx*u,gx*v,gx,gy*u,gy*v,gy,-(gx*u*u+gy*u*v),-(gx*u*v+gy*v*v)].forEach((q,j)=>J[j][i]=q)}
    const A=J.map(p=>J.map(q=>{let s=0;for(let i=0;i<n;i++)s+=p[i]*q[i];return s}));for(let i=0;i<8;i++)A[i][i]*=1.02;
    return{w,h,n,T,X,Y,J,A,dx}}
  setFrame(g,w,h){this.P=[{g,w,h}];while(w>70&&this.P.length<5){const W=w>>1,Q=h>>1,o=new Float32Array(W*Q);
      for(let y=0;y<Q;y++)for(let x=0;x<W;x++){const i=2*y*w+2*x;o[y*W+x]=(g[i]+g[i+1]+g[i+w]+g[i+w+1])/4}this.P.push({g:g=o,w:w=W,h:h=Q})}}
  patch(l,H){const c=app(H,0,0),e=app(H,l.dx,0),f=app(H,0,l.dx),sp=Math.max(Math.hypot(e[0]-c[0],e[1]-c[1]),Math.hypot(f[0]-c[0],f[1]-c[1]));
    let k=0;while(k<this.P.length-1&&sp/(1<<k)>1.45)k++;const{g,w,h}=this.P[k],s=1/(1<<k),o=new Float32Array(l.n);let out=0;
    for(let i=0;i<l.n;i++){const X=l.X[i],Y=l.Y[i],q=H[6]*X+H[7]*Y+H[8];let x=(H[0]*X+H[1]*Y+H[2])/q*s-.5,y=(H[3]*X+H[4]*Y+H[5])/q*s-.5;
      if(!(x>=0&&y>=0&&x<w-1&&y<h-1)){out++;x=Math.min(w-1.01,Math.max(0,x||0));y=Math.min(h-1.01,Math.max(0,y||0))}
      const a=x|0,b=y|0,fx=x-a,fy=y-b,j=b*w+a;o[i]=(g[j]*(1-fx)+g[j+1]*fx)*(1-fy)+(g[j+w]*(1-fx)+g[j+w+1]*fx)*fy}
    if(out>l.n*.25)return null;return norm(blur3(o,l.w,l.h),l.w,l.h)}
  ncc(l,H){const I=this.patch(l,H);if(!I||I.raw<1.2)return-1;let s=0;for(let i=0;i<l.n;i++)s+=I[i]*l.T[i];return s}
  refine(l,H,it){let best=this.ncc(l,H),B=H;
    for(let k=0;k<it;k++){const I=this.patch(l,H);if(!I)break;let c=0;for(let i=0;i<l.n;i++)c+=I[i]*l.T[i];if(c>best){best=c;B=H}
      if(c<.05)break;const b=l.J.map(j=>{let s=0;for(let i=0;i<l.n;i++)s+=j[i]*(I[i]/Math.max(.35,c)-l.T[i]);return s});
      const p=solve8(l.A,b);if(p.some(v=>!isFinite(v)))break;const m=Math.max(...p.map(Math.abs)),f=m>.25?.25/m:1;
      H=mul(H,inv([1+p[0]*f,p[1]*f,p[2]*f,p[3]*f,1+p[4]*f,p[5]*f,p[6]*f,p[7]*f,1]));H=H.map(v=>v/H[8]);if(m<.0006)break}
    const c=this.ncc(l,H);if(c>best){best=c;B=H}return[B,best]}
  sane(H){const q=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>app(H,HCX+a*HW,HCY+b*HH));let s=0;
    for(let i=0;i<4;i++){const a=q[i],b=q[(i+1)%4],c=q[(i+2)%4],z=(b[0]-a[0])*(c[1]-b[1])-(b[1]-a[1])*(c[0]-b[0]);if(z<=0)return false;s+=a[0]*b[1]-b[0]*a[1]}
    const d=(i,j)=>Math.hypot(q[i][0]-q[j][0],q[i][1]-q[j][1]),t=d(0,1),b=d(2,3),l=d(1,2),r=d(3,0),as=(l+r)/(t+b);
    return s/2>500&&as>.65&&as<3.2&&Math.max(t/b,b/t)<1.8&&Math.max(l/r,r/l)<1.8}
  proposals(){ // light or dark blobs shaped like the paddle head, at several thresholds
    const{g,w,h}=this.P[this.P[0].w>400||this.P[0].h>400?1:0],sc=this.P[0].w/w,n=w*h,hist=new Uint32Array(256);for(let i=0;i<n;i++)hist[g[i]|0]++;
    const th=[];let acc=0,q=1;for(let v=0;v<256;v++){acc+=hist[v];while(q<16&&acc>=n*q/16){th.push(v+.5);q++}}
    let lo=0,hi=255;while(!hist[lo])lo++;while(!hist[hi])hi--;for(let i=1;i<9;i++)th.push(lo+(hi-lo)*i/9);
    th.sort((a,b)=>a-b);const T=th.filter((v,i)=>!i||v-th[i-1]>2),out=[],lab=new Int32Array(n),st=new Int32Array(n);
    for(const t of T){lab.fill(0);let id=0;
      for(let s=0;s<n;s++)if(!lab[s]){id++;const on=g[s]>t;let top=0,a=0,x0=w,x1=0,y0=h,y1=0;st[top++]=s;lab[s]=id;
        while(top){const i=st[--top],x=i%w,y=(i/w)|0;a++;if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y;
          if(x&&!lab[i-1]&&g[i-1]>t===on){lab[i-1]=id;st[top++]=i-1}if(x<w-1&&!lab[i+1]&&g[i+1]>t===on){lab[i+1]=id;st[top++]=i+1}
          if(y&&!lab[i-w]&&g[i-w]>t===on){lab[i-w]=id;st[top++]=i-w}if(y<h-1&&!lab[i+w]&&g[i+w]>t===on){lab[i+w]=id;st[top++]=i+w}}
        if(a<260||a>n*.75||Math.min(x1-x0,y1-y0)<14)continue;const r=this.head(lab,id,w,x0,y0,x1,y1);if(r)out.push(r.map(v=>v*sc))}}
    // merge near-duplicates (cx,cy,half-width vector ux,uy, half-height hh)
    const u=[];for(const p of out)if(!u.some(q=>Math.hypot(p[0]-q[0],p[1]-q[1])<q[4]*.06&&Math.abs(p[4]-q[4])<q[4]*.06&&Math.abs(p[2]*q[3]-p[3]*q[2])<.1*Math.hypot(p[2],p[3])*Math.hypot(q[2],q[3])))u.push(p);return u}
  head(lab,id,W,x0,y0,x1,y1){const w=x1-x0+3,h=y1-y0+3,n=w*h,d=new Float32Array(n).fill(1e4),st=[0];d[0]=0;
    const L=(x,y)=>x>0&&y>0&&x<w-1&&y<h-1&&lab[(y+y0-1)*W+x+x0-1]===id;
    while(st.length){const i=st.pop(),x=i%w,y=(i/w)|0;for(const[a,b]of[[1,0],[-1,0],[0,1],[0,-1]]){const u=x+a,v=y+b,j=v*w+u;if(u>=0&&v>=0&&u<w&&v<h&&d[j]&&!L(u,v)){d[j]=0;st.push(j)}}}
    // distance from the outline, with the engraved lines filled in
    for(let y=1;y<h-1;y++)for(let x=1;x<w-1;x++){const i=y*w+x;d[i]=Math.min(d[i],d[i-1]+1,d[i-w]+1,d[i-w-1]+1.414,d[i-w+1]+1.414)}
    let r=0,mi=0;for(let y=h-2;y>0;y--)for(let x=w-2;x>0;x--){const i=y*w+x;d[i]=Math.min(d[i],d[i+1]+1,d[i+w]+1,d[i+w+1]+1.414,d[i+w-1]+1.414);if(d[i]>r){r=d[i];mi=i}}
    if(r<6)return null;const e=r*.36,s=[mi];d[mi]=-d[mi];let c=0,sx=0,sy=0,xx=0,yy=0,xy=0; // drop the thin stick, keep the head
    while(s.length){const i=s.pop(),x=i%w,y=(i/w)|0;c++;sx+=x;sy+=y;xx+=x*x;yy+=y*y;xy+=x*y;for(const j of[i-1,i+1,i-w,i+w])if(d[j]>e){d[j]=-d[j];s.push(j)}}
    sx/=c;sy/=c;xx=xx/c-sx*sx;yy=yy/c-sy*sy;xy=xy/c-sx*sy;const D=Math.sqrt((xx-yy)**2/4+xy*xy),l1=(xx+yy)/2+D,l2=(xx+yy)/2-D;
    let hh=Math.sqrt(3*l1),hw=Math.sqrt(3*Math.max(0,l2));if(c<hh*hw*4*.86)return null;hh+=e;hw+=e;const as=hh/hw;if(as<1.02||as>2.5)return null;
    const a=.5*Math.atan2(2*xy,xx-yy);// long axis
    return[sx+x0-1+.5,sy+y0-1+.5,Math.sin(a)*hw,-Math.cos(a)*hw,hh]}
  toH([cx,cy,ux,uy,hh],flip){const f=flip?-1:1,W=Math.hypot(ux,uy),ax=ux/HW*f,ay=uy/HW*f,bx=-uy/W*hh/HH*f,by=ux/W*hh/HH*f;
    return[ax,bx,cx-ax*HCX-bx*HCY,ay,by,cy-ay*HCX-by*HCY,0,0,1]}
  detect(guide,route){const[C,F]=this.L,c=[];if(route!==0)for(const H of this.figures())c.push([this.ncc(C,H),H]);if(route!==1)for(const p of this.proposals()){for(const f of[0,1]){const H=this.toH(p,f);c.push([this.ncc(C,H),H]);
        if(Math.abs(p[4]/Math.hypot(p[2],p[3])-1)<.22){const W=Math.hypot(p[2],p[3]),k=p[4]/W,H2=this.toH([p[0],p[1],-p[3]*k,p[2]*k,W],f);c.push([this.ncc(C,H2),H2])}}}
    if(guide){c.push([this.ncc(C,guide),guide])}
    c.sort((a,b)=>b[0]-a[0]);let best=[null,0];
    for(const[s,H]of c.slice(0,7)){if(s<.12)break;const[A]=this.refine(C,H,14);const[B,v]=this.refine(F,A,10);if(v>best[1]&&this.sane(B))best=[B,v];if(v>.7&&best[0])break}
    return best}
  step(guide,still){ // call after setFrame; returns pose or null
    const F=this.L[1],C=this.L[0];
    if(this.H){let[H,s]=this.refine(F,this.H,7);if(s<.6){const[A]=this.refine(C,this.H,14),r=this.refine(F,A,8);if(r[1]>s)[H,s]=r}
      if(s>.4&&this.sane(H)){this.H=H;this.score=s;this.miss=0;return H}
      if(++this.miss<4)return this.H;this.H=null}
    this.turn=1-(this.turn||0);const[H,s]=this.detect(guide,still?undefined:this.turn);this.score=s;if(H&&s>.5){this.H=H;this.miss=0;return H}return null}
}
root.Vision={Tracker,app,mul,inv};
})(typeof self!=='undefined'?self:globalThis);
