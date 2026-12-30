// The dancer: strokes traced from the engraving (units: a 1000 x 1440 picture of the paddle head) and the rig that moves them.
(function(root){
const S=[ // [part, points...]
['head',490,192,505,172,530,161],['head',532,182,524,210,500,232],
['head',490,222,472,224,461,240,470,257,461,274,478,288,505,289],
['head',510,238,514,265,508,292,520,312],
['head',596,203,574,198,560,178,560,164,578,155,600,170,625,178,640,202,645,236,658,268,655,302],
['head',603,214,606,250,598,280,588,306,570,324],
['armL',425,435,390,447,350,452,318,455,300,440,285,430],['armL',255,458,280,452,302,462],
['armL',420,470,370,480,315,487,303,464],
['chest',430,445,430,505,480,517,550,515,570,465,595,425],
['armR',620,320,650,360,661,410,656,450,675,510,688,560,685,605],
['armR',600,395,625,460,640,530,655,600,672,660,690,672,720,665,758,680],
['skirt',430,525,370,540,320,570,287,605],['skirt',375,568,330,600,305,640,295,675],['skirt',362,620,345,650,335,680],
['skirt',425,560,390,600,372,645],['skirt',430,580,415,640,405,690],['skirt',440,540,445,600,460,650,460,700],
['skirt',478,540,480,600,500,660,500,715],['skirt',510,540,520,600,540,650,545,695],['skirt',535,540,560,585,610,630,640,700],
['skirt',555,615,580,660,588,712],['skirt',565,540,590,570,620,587],
['leg',372,645,358,700,365,790,385,900,410,1000,430,1080,455,1150,478,1190],
['foot',430,700,418,780,415,870,430,900,480,940,550,990,620,1050,670,1110,688,1155],
['leg',548,715,530,775,497,832],
['foot',480,855,530,880,570,940,625,1010,670,1035,690,1070,705,1112],
['leg',470,970,490,1010,482,1080,495,1110,518,1130,512,1190,490,1243]
].map(a=>({part:a[0],p:pairs(a.slice(1))}));
const LEI=[[428,325,20],[468,315,20],[420,368,21],[436,405,21],[478,411,20],[520,415,20],[560,392,20],[583,358,18],[594,325,16]];
for(const [x,y,r] of LEI){const p=[];for(let i=0;i<=8;i++){const a=i*Math.PI/4;p.push([x+Math.cos(a)*r,y+Math.sin(a)*r*.85])}S.push({part:'chest',p,lei:1})}
function pairs(a){const o=[];for(let i=0;i<a.length;i+=2)o.push([a[i],a[i+1]]);return o}
const ss=(a,b,x)=>{x=Math.min(1,Math.max(0,(x-a)/(b-a)));return x*x*(3-2*x)};
const rot=(p,c,a)=>{const s=Math.sin(a),k=Math.cos(a),x=p[0]-c[0],y=p[1]-c[1];return[c[0]+x*k-y*s,c[1]+x*s+y*k]};
const D=Math.PI/180;
// arm poses, four beats each: left elbow, right shoulder, right elbow (degrees from the engraved pose)
const POSES=[[12,-28,-12],[34,-78,-14],[62,-118,-26],[30,-72,-34],[-8,-40,-22],[48,-100,-10]];
function pose(t,amt){
  const k=t/4,i=Math.floor(k),f=ss(0,.55,k-i),n=POSES.length,A=POSES[((i-1)%n+n)%n],B=POSES[(i%n+n)%n];
  const m=j=>(A[j]+(B[j]-A[j])*f)*D*amt, w=Math.PI*t;
  return{t,amt,eL:m(0)+Math.sin(w-.4)*9*D*amt,hL:Math.sin(w-1.5)*30*D*amt,
    sR:m(1)+Math.sin(w+.3)*7*D*amt,eR:m(2)+Math.sin(w-.7)*13*D*amt,hR:Math.sin(w-1.8)*32*D*amt,
    head:Math.sin(w/2)*6*D*amt}}
const hip=(t,amt)=>[Math.sin(Math.PI*t)*46*amt,(1-Math.cos(2*Math.PI*t))*7*amt];
function move(part,p,P){
  const {t,amt}=P,h=hip(t,amt);let[x,y]=p;
  const chest=q=>{const w=ss(330,540,q[1]);const r=rot(q,[510,520],-h[0]*.0011*(1-w*.5));return[r[0]+h[0]*(-.12+w*1.0),r[1]+h[1]*(.6+.4*w)]};
  if(part==='chest')return chest(p);
  if(part==='head')return chest(rot(p,[560,330],P.head));
  if(part==='armL'){const d=430-x;
    p=rot(p,[312,465],P.hL*ss(105,150,d));p=rot(p,[425,452],P.eL*ss(-5,45,d));
    const c=chest([430,440]);return[p[0]+c[0]-430,p[1]+c[1]-440]}
  if(part==='armR'){const d=(x-608)*.2+(y-350)*.98;
    p=rot(p,[672,655],P.hR*ss(285,325,d)-ss(285,325,d)*18*D*amt);p=rot(p,[652,480],P.eR*ss(95,165,d));p=rot(p,[610,350],P.sR*ss(-20,60,d));
    const c=chest([610,350]);return[p[0]+c[0]-610,p[1]+c[1]-350]}
  if(part==='skirt'){const s=ss(515,730,y)*1.0,l=hip(t-.34*s,amt),fl=Math.sin(Math.PI*2*t+x*.03)*7*s*amt;
    return[x+l[0]*(1+.35*s)+fl,y+l[1]-Math.abs(l[0])*.12*s]}
  // legs: hips move, feet stay; the knee bows a little with the bend
  const w=1-ss(620,part==='foot'?1080:1190,y),kn=Math.sin(Math.PI*Math.min(1,Math.max(0,(y-650)/560)));
  let q=[x+h[0]*w+kn*(12*Math.sin(Math.PI*t+.5))*amt,y+h[1]*w];
  if(part==='foot'){const lift=Math.max(0,Math.sin(Math.PI*t/2))*amt,g=ss(880,1150,y);q=[q[0]+lift*14*g,q[1]-lift*30*g]}
  return q}
function path(c,pts,close){ // smooth curve through points
  c.beginPath();const n=pts.length;c.moveTo(...pts[0]);
  const g=i=>close?pts[(i+n)%n]:pts[Math.min(n-1,Math.max(0,i))];
  for(let i=0;i<(close?n:n-1);i++){const a=g(i-1),b=g(i),d=g(i+1),e=g(i+2);
    c.bezierCurveTo(b[0]+(d[0]-a[0])/6,b[1]+(d[1]-a[1])/6,d[0]-(e[0]-b[0])/6,d[1]-(e[1]-b[1])/6,d[0],d[1])}
  if(close)c.closePath()}
const F={
 leg:pairs([425,560,372,645,358,700,365,790,385,900,410,1000,430,1080,455,1150,478,1190,490,1243,512,1190,518,1130,495,1110,482,1080,490,1010,470,970,455,880,480,700,480,560]),
 foot:pairs([440,560,430,700,418,780,415,870,430,900,480,940,550,990,620,1050,670,1110,688,1155,705,1112,690,1070,670,1035,625,1010,570,940,530,880,500,845,530,775,548,715,550,560]),
 armR:pairs([600,335,620,320,650,360,661,410,656,450,675,510,688,560,686,605,694,648,725,650,758,680,720,672,690,674,672,660,655,600,640,530,625,460,600,395]),
 armL:pairs([440,432,425,435,390,447,350,452,318,453,300,440,285,430,278,446,255,458,280,460,303,466,315,487,370,480,420,470,440,470]),
 torso:pairs([430,350,430,505,425,535,565,535,552,512,572,462,600,420,622,335,585,310,535,310,480,325]),
 top:pairs([430,425,430,505,480,517,550,515,571,463,594,425,520,432]),
 neck:pairs([528,280,524,345,590,345,590,280]),
 face:pairs([530,185,512,235,514,275,528,308,556,326,584,308,600,275,606,235,592,205,562,180]),
 hairBack:pairs([505,172,575,150,625,178,645,235,660,300,652,345,610,352,600,300,560,200,515,230,520,330,478,330,466,285,462,245,470,215,488,192]),
 hairTop:pairs([507,236,498,205,515,170,575,150,625,178,642,222,612,270,604,222,565,182,532,186])};
function draw(c,P,o){ // o:{color 0..1, ink, k: line weight}
  c.lineCap=c.lineJoin='round';const M=(part,pts)=>pts.map(p=>move(part,p,P));
  if(o.color>0){c.save();c.globalAlpha*=o.color;
    const f=(part,n,col)=>{path(c,M(part,F[n]),true);c.fillStyle=col;c.fill()},sk='#c98255',sd='#b36f45';
    f('head','hairBack','#2b1712');f('foot','foot',sd);f('leg','leg',sk);f('armR','armR',sk);f('chest','torso',sk);f('chest','top','#d6263f');
    for(let i=0;i<34;i++){const j=(i*13)%34,u=j/33,x0=426+u*138,a=(u-.5)*2.5,L=170+((j*7)%5)*7-Math.abs(u-.5)*20;
      const pts=[[x0,518],[x0+Math.sin(a)*L*.35,518+L*.35],[x0+Math.sin(a)*L*.95,518+L*.7+Math.cos(a)*L*.03],[x0+Math.sin(a)*L*1.12,518+L]];
      path(c,M('skirt',pts));c.strokeStyle=['#4f8f2f','#86b23c','#d9b64a','#3b7a34','#a9c24d'][j%5];c.lineWidth=13;c.stroke()}
    path(c,M('skirt',[[422,522],[490,532],[568,522]]));c.strokeStyle='#e8c65a';c.lineWidth=16;c.stroke();
    f('head','neck',sd);f('head','face',sk);f('head','hairTop','#2b1712');
    c.strokeStyle='#4a1f16';c.lineWidth=5;path(c,M('head',[[526,246],[536,252],[546,247]]));c.stroke();path(c,M('head',[[570,247],[580,252],[590,246]]));c.stroke();
    c.strokeStyle='#a81f30';c.lineWidth=6;path(c,M('head',[[542,285],[557,294],[573,284]]));c.stroke();
    LEI.forEach(([x,y,r],i)=>flower(c,move('chest',[x,y],P),r*1.35,['#ff4f7b','#fff3dc','#ffb52e'][i%3],P.t*.2+i));
    f('armL','armL',sk);flower(c,move('head',[486,250],P),32,'#ff3b4e',.4);
    c.restore()}
  c.strokeStyle=o.ink;c.fillStyle=o.ink;
  for(const s of S){if(o.color>.5&&(s.lei||s===S.find(q=>q.part==='skirt')))continue;c.lineWidth=(s.lei?9:o.k||13)*(o.color>.5?.55:1);path(c,M(s.part,s.p));c.stroke()}
}
function flower(c,[x,y],r,col,a){c.fillStyle=col;for(let i=0;i<5;i++){const b=a+i*Math.PI*.4;c.beginPath();c.ellipse(x+Math.cos(b)*r*.52,y+Math.sin(b)*r*.52,r*.52,r*.38,b,0,7);c.fill()}c.fillStyle='#ffd84d';c.beginPath();c.arc(x,y,r*.22,0,7);c.fill()}
root.Dancer={S,pose,draw,path};
})(typeof self!=='undefined'?self:globalThis);
