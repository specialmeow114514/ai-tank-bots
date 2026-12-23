// Mythos | 弹道擂台 v3 | 02号
// 下半场。每局重新构图，所有位置、敌车轨迹和瞄准信息仅在本局保留。
// 单位为像素、秒和弧度。每个决策周期有 6 帧，最多移动 10.8 像素、旋转 0.384 弧度。

const PI=Math.PI, TAU=PI*2, sq=x=>x*x;
function wrap(a){return a>PI?a-TAU:a< -PI?a+TAU:a}
function dist(a,b){return Math.sqrt(sq(a.x-b.x)+sq(a.y-b.y))}
function ang(a,b){return Math.atan2(b.y-a.y,b.x-a.x)}
function clamp(x,a,b){return x<a?a:x>b?b:x}
const C={x:640,y:320};

// 从中心四格反推撤离路线。by 是保守的最迟离开时间，同时受本格和下一格限制。
// home 指向返程的下一个格子，允许暂时背离圆心绕过墙壁。
let grid=null,box=null;
function cell(q){return clamp(q.x>>6,0,19)+20*clamp(q.y>>6,0,9)}
function makeGrid(s){
 grid=[];box=[];
 for(let i=0;i<200;i++){
   let x=i%20,y=i/20|0;
   let g={x:32+64*x,y:32+64*y,id:i,n:[],right:x<19,down:y<9,by:-100,home:null};
   g.d=dist(g,C);grid.push(g);
 }
 for(let w of s.walls){
   let l=Math.min(w[0],w[2]),r=Math.max(w[0],w[2]),u=Math.min(w[1],w[3]),d=Math.max(w[1],w[3]);
   box.push({l:l-17.6,r:r+17.6,u:u-17.6,d:d+17.6});
   if(l===r&&l>0&&l<1280)for(let y=u;y<d;y+=64)grid[(y>>6)*20+(l>>6)-1].right=false;
   if(u===d&&u>0&&u<640)for(let x=l;x<r;x+=64)grid[((u>>6)-1)*20+(x>>6)].down=false;
 }
 let q=[];
 for(let g of grid){
   let i=g.id;
   if(g.right){g.n.push(i+1);grid[i+1].n.push(i)}
   if(g.down){g.n.push(i+20);grid[i+20].n.push(i)}
   if(g.d<46){g.by=44.55;g.home=g.id;q.push(g)}
   g.shelter=46-(g.d+32)/46;
 }
 for(let i=0;i<q.length&&i<500;i++){
    let a=q[i];
    for(let ix of a.n){
       let b=grid[ix],last=Math.min(a.by-.88,b.shelter);
       if(last>b.by+.001){b.by=last;b.home=a.id;q.push(b)}
    }
 }
}

// 从物资格向外做一次广度优先搜索，用最少跨格数估计对手的到达时间。
function field(start){
 let steps=new Int16Array(200);steps.fill(500);
 let q=[start];steps[start]=0;
 for(let k=0;k<q.length;k++){
   let id=q[k],next=steps[id]+1;
   for(let j of grid[id].n)if(steps[j]===500){steps[j]=next;q.push(j)}
 }
 return steps;
}
function length(p,m){let d=0;for(let q of p){d+=dist(m,q);m=q}return d}
function route(api,m,g){
  if(api.clear(m.x,m.y,g.x,g.y,14.41))return [g];
  return api.path(m.x,m.y,g.x,g.y);
}
const lootCost=[];
let goal=null,path=[],pickup='',still=0,panic=0;
let lastDrive=0,blocked=0;
const trail=[];
function homeStep(m,here){
 let p=grid[here.home];
 if(!p||p===here)return here;
 if(p.y===here.y&&Math.abs(m.y-here.y)>13.2)
    return {x:here.x+Math.sign(p.x-here.x)*10,y:here.y};
 if(p.x===here.x&&Math.abs(m.x-here.x)>13.2)
    return {y:here.y+Math.sign(p.y-here.y)*10,x:here.x};
 return p;
}

// 在敌人还没开火时，预测它可能攻到的走廊，寻找隔着多堵墙的近端掩体。
let coverPoint=null,coveredAt=-100,coverFrom=-1;
function reserve(s,m,warn,here){
 let e=warn.e,ci=cell(e);
 if(coverPoint&&ci===coverFrom&&s.tick-coveredAt<6&&coverPoint.by>s.time+3)return coverPoint;
 let d1=lootCost[here.id]||(lootCost[here.id]=field(here.id));
 let d2=lootCost[ci]||(lootCost[ci]=field(ci));
 let best=-1e9,out=here;
 for(let q of grid){
   let n=d1[q.id];
   if(n>6||q.by<s.time+4.2+n*.83||q.d>570)continue;
   let r=dist(e,q),d=dist(m,q);
   // 以通路距离和直线距离之差估计墙壁的保护作用。
   let maze=Math.min(350,Math.max(0,53*d2[q.id]-r));
   let v=Math.min(690,r)*.83+.52*maze-(d*.23+n*17)-q.d*(s.time>28?.45:.12);
   if(q.n.length===1)v-=61;
   if(q===coverPoint)v+=33;
   if(v>best){best=v;out=q}
 }
 coverFrom=ci;coveredAt=s.tick;coverPoint=out;
 return out;
}
// 在补给、掩体、进攻位置与圈心之间选目标，给保留原路线的小幅加分以避免反复换向。
function navigate(s,api,m,foes,warn){
  let here=grid[cell(m)], slack=here.by-s.time;
  panic=clamp((4.7-slack)/3.6,0,1);
  if(trail.length===9){
    let old=trail.shift();
    if(goal&&dist(m,old)<16&&dist(m,goal)>36&&here.d>46&&(s.time>26||!warn)){
       blocked=7;
    }
  }
  trail.push({x:m.x,y:m.y});
  if(blocked>0)blocked--;
  let key=s.items.map(i=>i.x+'/'+i.y).join(',')+m.weapon+!!warn;
  if(!goal || s.tick%5===0 || key!==pickup || !path.length || still>8 || (panic>.7&&goal.type)){
    pickup=key;
    let best=-1e9, chosen=null,way=null;
    function consider(g,p,val){
      let d=length(p,m);
      if(!p.length)return;
      let l=val-d;
      if(warn&&s.time<42){
        let e=warn.e;
        let retreat=clamp((37-s.time)/3,0,1);
        let hidden=!api.clear(e.x,e.y,g.x,g.y,3);
        l+=(1-panic)*(Math.min(dist(g,e),540)*.76*retreat-(hidden?0:420));
        if(s.time>=33&&hidden&&g.d<152)l+=42;
        if(g.type==='shield')l+=165;
      }
      if(goal&&dist(goal,g)<2)l+=52;
      if(l>best){best=l;chosen=g;way=p}
    }
    let sx=m.x>640?1:-1,sy=m.y>320?1:-1;
    for(let i of [89,90,109,110]){
       let q=grid[i],p=route(api,m,q);
       let val=0;
       if(s.time>27&&s.time<42&&foes.length){
         let e=foes[0],d=dist(e,q);
         if(d<180&&api.clear(e.x,e.y,q.x,q.y,3))val-=m.weapon==='laser'?0:105;
         if(q.n.length<2)val-=60;
       }
       consider(q,p,val);
    }
    if(warn&&s.time>=32&&s.time<41&&here.d<225&&slack>4.1){
      // 有墙且比对手更靠近圈心，可以暂时守住掩体。
      let e=warn.e;
      if(!api.clear(e.x,e.y,here.x,here.y,3)){
        let edge=dist(e,C)-here.d;
        let patience=clamp((slack-4.1)/1.7,0,1);
        consider(here,[here],(edge>45?35:-50)*patience-here.d*(1.1-.68*patience));
      }
      for(let id of here.n){
        let p=grid[id];
        if(p.d>=here.d||p.by<s.time+3||api.clear(e.x,e.y,p.x,p.y,3))continue;
        consider(p,route(api,m,p),-p.d*.56);
      }
    }
    if(warn&&s.time<36&&panic<.58&&!loadLevel){
      let q=reserve(s,m,warn,here),p=route(api,m,q);
      consider(q,p,432+length(p,m)*.72-q.d*.22);
    }
    if(s.time<37&&panic<.55){
      let nearest=foes[0], wantHide=m.shield<1.7&&m.weapon!=='laser'&&s.time<25;
      if(wantHide){
        for(let i of [0,1]){
          let q=grid[cell({x:640+sx*224,y:320+sy*(i?-96:96)})];
          let p=route(api,m,q);
          consider(q,p,60-Math.max(0,305-(nearest?dist(q,nearest):800)));
        }
      }
      if(nearest&&m.weapon!=='laser'&&m.shield>2.4&&nearest.shield<.35&&dist(m,nearest)<260&&s.time<37){
        let p=route(api,m,nearest);
        if(length(p,m)<(m.shield-.75)*81)consider(nearest,p,205);
      }
      if(nearest&&m.weapon==='laser'&&!warn&&nearest.shield<2&&s.time<33){
        let p=route(api,m,nearest);
        if(grid[cell(nearest)].by>s.time+length(p,m)/84+4)consider(nearest,p,410);
      }

      for(let it of s.items){
        if(it.type==='spread'||(it.type==='laser'&&m.weapon==='laser')||(it.type==='shield'&&m.shield>5))continue;
        let p=route(api,m,it),d=length(p,m),c=dist(it,C);
        if(s.time+d/82+3.8>grid[cell(it)].by||d>950)continue;
        let enemy=1200;
        let cost=lootCost[cell(it)]||(!loadLevel&&(lootCost[cell(it)]=field(cell(it))));
        for(let i=0;i<foes.length;i++){
          let e=foes[i],turns=cost?cost[cell(e)]:0;
          enemy=Math.min(enemy,Math.max(dist(e,it),turns*50-20));
        }
        let contested=enemy<d-22?Math.min(840,2.45*(d-enemy)+192):0;
        if(enemy<208&&it.type==='laser'&&d>enemy+37&&m.shield<1.8)contested+=700;
        let val=(it.type==='laser'?1060:885)-c*.12-contested;
        if(it.type==='shield'&&m.shield>d/100+1.8)val-=640;
        if(m.weapon==='laser'&&d>215&&!warn)val-=480;
        if(d<135&&d<enemy+35)val+=202;
        consider(it,p,val);
      }
    }
    goal=chosen||here;path=way||[goal];
    still=0;
  }
  if(s.time>26&&here.d>46&&here.home!=null&&(slack<3.7||blocked)){
    if(blocked)panic=Math.max(panic,s.time>32 ? 0.93:.52);
    return homeStep(m,here);
  }
  if(blocked&&!warn&&goal&&goal.type&&cell(goal)!==here.id&&dist(here,m)>13&&!api.clear(m.x,m.y,path[0].x,path[0].y,14.25))return here;
  if(here.d<46&&s.time>42.3){
    let best=1e5,point=here;
    for(let d of [0,17.65,24.96]){
       for(let i=0;i<8;i++){
         if(d===0&&i>0)break;
         let g={x:640+d*Math.cos(i*PI/4),y:320+d*Math.sin(i*PI/4)};
         let v=d+dist(g,m)*.09;
         if(v<best&&api.clear(m.x,m.y,g.x,g.y,14.39)){point=g;best=v}
       }
    }
    if(best<1e5)return point;
    return {x:640+(here.x>640?17.61:-17.61),y:320+(here.y>320?17.61:-17.61)};
  }
  while(path.length>1 && (dist(path[0],m)<9 || api.clear(m.x,m.y,path[1].x,path[1].y,14.5)))path.shift();
  if(path.length>1&&dist(m,path[0])<31){
    let u=path[0],z=path[1],f=Math.min(1,26/(dist(u,z)||1));
    let g={x:u.x+(z.x-u.x)*f,y:u.y+(z.y-u.y)*f};
    if(api.clear(m.x,m.y,g.x,g.y,14.4))return g;
  }
  return path[0];
}

// 只投影未来 0.8 秒能接近己车的炮弹，按时间分桶。自己的首段弹道不造成伤害。
function clouds(s,api,m){
 const b=[[],[],[],[],[],[],[],[],[]];
 let last=0;
 for(let z of s.bullets){
   let d=dist(z,m);
   if(d>239||d>249*z.life+38)continue;
   let tr=api.trace(z.x,z.y,Math.atan2(z.vy,z.vx),Math.min(115,z.life*140),Math.max(0,10-z.bounces));
   let i=1;
   for(let k=1;k<=8;k++){
     let r=14*k;
     while(i<tr.length&&tr[i].d<r-.00001)i++;
     if(i>=tr.length)break;
     if(i===1&&z.owner===m.id&&!z.bounces)continue;
     let a=tr[i-1],t=tr[i],u=(r-a.d)/(t.d-a.d||1);
     let x=a.x+(t.x-a.x)*u,y=a.y+(t.y-a.y)*u;
     if(sq(x-m.x)+sq(y-m.y)<sq(10.8*k+42)){
       b[k].push(x,y);
       last=k;
     }
   }
 }
 b.last=last;
 return b;
}
// 对可行的墙面镜像目标，筛出一次反弹的候选角，实际通路仍用裁判弹道校验。
function banks(o,t,limit,emit,max){
 let count=0;
 let lx=Math.min(o.x,t.x),rx=Math.max(o.x,t.x),ly=Math.min(o.y,t.y),ry=Math.max(o.y,t.y);
 let dx=t.x-o.x,dy=t.y-o.y;
 for(let i=0;i<=20&&count<max;i++){
   let line=i*64;
   if(line<lx-6.2||line>rx+6.2){
     let f=line+(line<lx?6.2:-6.2),a=2*f-o.x-t.x;
     if(a*a+dy*dy>limit*limit)continue;
     let q=o.y+dy*(f-o.x)/a;
     let y=clamp(q>>6,0,9);
     if(i>0&&i<20&&grid[y*20+i-1].right){
       if(!(q-y*64<9&&y>0&&!grid[y*20+i-21].right)&&!((y+1)*64-q<9&&y<9&&!grid[y*20+i+19].right))continue;
     }
     emit(Math.atan2(dy,a));count++;
   }
 }
 for(let i=0;i<=10&&count<max;i++){
   let line=i*64;
   if(line<ly-6.2||line>ry+6.2){
     let f=line+(line<ly?6.2:-6.2),a=2*f-o.y-t.y;
     if(dx*dx+a*a>limit*limit)continue;
     let q=o.x+dx*(f-o.y)/a;
     let x=clamp(q>>6,0,19);
     if(i>0&&i<10&&grid[i*20+x-20].down){
       if(!(q-x*64<9&&x>0&&!grid[i*20+x-21].down)&&!((x+1)*64-q<9&&x<19&&!grid[i*20+x-19].down))continue;
     }
     emit(Math.atan2(a,dx));count++;
   }
 }
}

// 激光可见性。将墙按弹心半径膨胀，划分成 39×19 个开口矩形。
// 每束光的有效斜率区间会在矩形远角处分叉。碰壁时镜像光源并翻转该轴，
// 在展开的平面内仍然是直线。只保留覆盖目标邻域的部分。
const opticWalls=new Uint8Array(41*21),cut=new Float64Array(42);
let opticalReady=false;
function optics(s){
 for(let i=0;i<42;i++)cut[i]=Math.floor(i/2)*64+(i%2?6.2:-6.2);
 for(let w of s.walls){
   let a=Math.round(Math.min(w[0],w[2])/32),b=Math.round(Math.max(w[0],w[2])/32);
   let c=Math.round(Math.min(w[1],w[3])/32),d=Math.round(Math.max(w[1],w[3])/32);
   for(let y=c;y<=d;y++)for(let x=a;x<=b;x++)opticWalls[x+y*41]=1;
 }
 opticalReady=true;
}
function strip(x){return 1+((x+6.2)>>6)+((x-6.2)>>6)}
function patches(s,o,targets,radius,budget){
 if(!opticalReady)optics(s);
 let mark=new Uint8Array(861),map=[];
 for(let t of targets){
   let x1=Math.max(1,strip(t.x-radius)),x2=Math.min(39,strip(t.x+radius));
   let y1=Math.max(1,strip(t.y-radius)),y2=Math.min(19,strip(t.y+radius));
   for(let y=y1;y<=y2;y++)for(let x=x1;x<=x2;x++)mark[41*y+x]=1;
 }
 let start=strip(o.x)+41*strip(o.y),stack=[];
 for(let j=0;j<4;j++){
   let a=(j&1)?1:-1,b=(j&2)?1:-1;
   stack.push({i:start,ox:o.x,oy:o.y,sx:a,sy:b,n:0,a,b,l:0,h:1e6});
 }
 let k=0;
 const merges=new Int16Array(3444);
 let one=targets.length===1,tx=one?targets[0].x:0,ty=one?targets[0].y:0;
 function push(i,ox,oy,sx,sy,n,f,l,h){
   let id=i+861*((sx>0?1:0)+(sy>0?2:0));
   let slot=merges[id],old=slot>=k?stack[slot]:null;
   if(old&&old.ox===ox&&old.oy===oy&&old.n===n&&old.a===f.a&&old.b===f.b&&l<=old.h+1e-7&&h>=old.l-1e-7){
     if(l<old.l)old.l=l;
     if(h>old.h)old.h=h;
   }else{
     merges[id]=stack.length;
     stack.push({i,ox,oy,sx,sy,n,a:f.a,b:f.b,l,h});
   }
 }
 while(k<stack.length&&k<budget){
   let f=stack[k++],i=f.i,x=i%41,y=(i/41)|0,n=f.n;
   let sx=f.sx,sy=f.sy,ox=f.ox,oy=f.oy,l=f.l,h=f.h;
   let ex=cut[sx>0?x+1:x],ey=cut[sy>0?y+1:y];
   let dx=sx*(ex-ox),dy=sy*(ey-oy);
   if(dx*dx+dy*dy>1506000)continue;
   if(one&&n>=2){
     let u=(tx-ox)*sx,v=(ty-oy)*sy;
     let mx=dx-(x%2?51.6:12.4),my=dy-(y%2?51.6:12.4);
     if(n===3){
        if(u+radius<mx||v+radius<my||v-radius>h*(u+radius)||v+radius<l*(u-radius))continue;
     }else{
        let goY=u+radius>=mx && Math.max(v,2*my-v)-radius<=h*(u+radius);
        let goX=v+radius>=my && Math.max(u,2*mx-u)-radius<=(v+radius)/Math.max(l,1e-9);
        if(!goY&&!goX)continue;
     }
   }
   if(mark[i]){
     if(!map[i])map[i]=[];
     map[i].push(f);
   }
   let z=dy/Math.max(.0000001,dx);
   if(l+.000001<z){
     let w=i+sx,reflect=opticWalls[w];
     if(!reflect||n<3)push(reflect?i:w,reflect?ex*2-ox:ox,oy,reflect?-sx:sx,sy,n+reflect,f,l,Math.min(h,z));
   }
   if(h-.000001>z){
     let w=i+41*sy,reflect=opticWalls[w];
     if(!reflect||n<3)push(reflect?i:w,ox,reflect?ey*2-oy:oy,sx,reflect?-sy:sy,n+reflect,f,Math.max(l,z),h);
   }
 }
 return map;
}
function laserAngles(s,m,foes,probe,warn){
 if(warn&&loadLevel)return;
 let map=patches(s,m,foes,0,loadLevel===2?160:warn?195:570),count=0;
 for(let e of foes){
   let arr=map[strip(e.x)+41*strip(e.y)];
   if(!arr)continue;
   for(let f of arr){
     let dx=(e.x-f.ox)*f.sx,dy=(e.y-f.oy)*f.sy;
     if(dx<-.01||dy<-.01||dx*dx+dy*dy>1369000)continue;
     let lo=Math.atan(f.l),hi=Math.atan(f.h);
     let edge=Math.min(.001,(hi-lo)*.12);
     let c=clamp(Math.atan2(dy,dx),lo+edge,hi-edge);
     let x=f.a>0?c:PI-c;
     let a=f.b*x;
     if(Math.abs(Math.sin(Math.atan2(dy,dx)-c))*Math.sqrt(dx*dx+dy*dy)>18.5)continue;
     probe(a);
     if(++count>=24)return;
     let delay=clamp(Math.abs(wrap(a-m.angle))/3.84,.016,.1)*.52;
     c=clamp(Math.atan2(dy+delay*e.vy*f.sy,dx+delay*e.vx*f.sx),lo+edge,hi-edge);
     let b=f.b*(f.a>0?c:PI-c);
     if(Math.abs(a-b)>.00015)probe(b);
   }
 }
}
// 预警覆盖即将拾到激光的对手。车头前方密采样，其余方向用稀疏射线和镜像角补充。
function warning(s,api,m,foes){
 if(m.shield>1.0)return null;
 let e=null,range=1200,delay=0,others=[];
 for(let t of foes){
   let d=dist(t,m);
   if(t.weapon==='laser'&&d<960){
     if(d<range){if(e)others.push(e);range=d;e=t;delay=0}
     else others.push(t);
   }
 }
 if(!e){
   for(let it of s.items)if(it.type==='laser'){
     for(let t of foes){
       let dt=dist(it,t);
       if(dt<108&&dt<dist(it,m)+8&&dist(m,it)<range&&(dt<68||api.clear(t.x,t.y,it.x,it.y,13))){
         e={x:it.x,y:it.y,angle:t.angle,cooldown:t.cooldown,vx:0,vy:0};range=dist(m,it);delay=Math.max(0,(dt-24)/115);
       }
     }
   }
 }
 if(!e||range>900)return null;
 let rays=[];
 let delay0=Math.max(m.shield,e.cooldown,delay);
 function beam(a){
   let p=api.trace(e.x,e.y,a,Math.min(1152,range+550),3);
   for(let i=1;i<p.length;i++){
     let q=p[i-1],w=p[i],l=w.d-q.d;
     if(l<.001)continue;
     let u=(w.x-q.x)/l,v=(w.y-q.y)/l;
     let dx=m.x-q.x,dy=m.y-q.y,z=clamp(dx*u+dy*v,0,l);
     if(sq(dx-z*u)+sq(dy-z*v)<sq(i===1?50:89)){
       rays.push({x:q.x,y:q.y,u,v,l,t:Math.max(delay0,Math.abs(wrap(a-e.angle))/3.84)});
     }
   }
 }
 banks(e,m,1125,beam,10);
 if(!loadLevel&&m.weapon!=='laser'&&range<600){
   let a=ang(e,m);
   beam(a-.043);beam(a+.043);
   if(m.vx*m.vx+m.vy*m.vy>800)banks(e,{x:m.x+.36*m.vx,y:m.y+.36*m.vy},890,beam,8);
 }
 let around=loadLevel?7:15;
 for(let j=-around;j<around;j++)beam(wrap(e.angle+j*PI/around));
 let scan=loadLevel===2?10:loadLevel||m.weapon==='laser'?16:34;
 for(let j=-scan;j<=scan;j++)beam(wrap(e.angle+j*(.78/scan)));
 rays.sort((a,b)=>a.t-b.t);
 let keep=loadLevel===2?8:loadLevel?14:22;
 if(rays.length>keep)rays.length=keep;
 let peek=null;
 if(e.vx*e.vx+e.vy*e.vy>1300&&range<720){
    let px=e.x+.24*e.vx,py=e.y+.24*e.vy;
    if(api.clear(e.x,e.y,px,py,10))peek={x:px,y:py};
 }
 return {e,rays,delay0,others,peek};
}
function exposure(api,warning,x,y,k){
 let e=warning.e,t=k*.1;
 let risk=0,density=0;
 if(api.clear(e.x,e.y,x,y,3)){
   let turn=Math.abs(wrap(Math.atan2(y-e.y,x-e.x)-e.angle))/3.84;
   let gap=Math.max(turn,warning.delay0)-t;
   risk=gap<.025?850:gap<.16?470:gap<.3?275:145;
 }else if(k===3&&api.clear(e.x,e.y,x,y,0))risk=72;
 if(k===3&&risk<90&&warning.peek&&api.clear(warning.peek.x,warning.peek.y,x,y,3))risk=145;
 if(k===3||!loadLevel&&k===1)for(let o of warning.others)if(api.clear(o.x,o.y,x,y,3))risk=Math.max(risk,315);
 for(let r of warning.rays){
   let dx=x-r.x,dy=y-r.y,z=clamp(dx*r.u+dy*r.v,0,r.l);
   let off=sq(dx-z*r.u)+sq(dy-z*r.v);
   if(off<1024){
     density+=.019*(1024-off)/(1+2*r.t);
     let gap=r.t-t;
     let v=gap<.025?745:gap<.17?405:gap<.34?235:137;
     risk=Math.max(risk,v*clamp((32-Math.sqrt(off))*.069,0,1));
   }
 }
 return risk+Math.min(144,density);
}

// 优先找本轮能开火的激光。对接近目标的反射线按反弹奇偶性修正角度，再重新验算。
let lock=null;
function laserAim(s,api,m,foes,warning){
 if(!m.ammo||m.cooldown>.6)return null;
 let best=0,shot=null,refine=[],propose=loadLevel<2;
 function ray(a){
   a=Math.round(wrap(a)*10000)*.0001;
   let delta=Math.abs(wrap(a-m.angle));
   let now=delta<=.38394&&m.cooldown<.101;
   let time=Math.max((Math.ceil(delta/.064)||1)/60,m.cooldown);
   let tr=api.trace(m.x,m.y,a,1152,3);
   for(let j=1;j<tr.length;j++){
     let q=tr[j-1],z=tr[j],l=z.d-q.d;
     if(l<.001)continue;
     let ux=(z.x-q.x)/l,uy=(z.y-q.y)/l,first=1e7,hit=null,miss=1e7;
     for(let e of s.tanks)if(e.alive&&(j>1||e.id!==m.id)){
       let dt=e.id===m.id?0:Math.min(.072,time)*.52;
       let dx=e.x-q.x+dt*e.vx,dy=e.y-q.y+dt*e.vy;
       let along=clamp(dx*ux+dy*uy,0,l);
       let err=sq(dx-along*ux)+sq(dy-along*uy);
       if(propose&&j>1&&e.team!==m.team&&err>7&&err<sq(53)&&along>1&&along<l-1&&q.d+along>68&&refine.length<22){
         let cross=ux*dy-uy*dx;
         let b=wrap(a+Math.atan2(j%2?cross:-cross,q.d+along));
         refine.push({b,c:Math.abs(wrap(b-m.angle))+.00016*err});
       }
       let near=along-Math.sqrt(Math.max(0,302.76-err));
       if(err<=302.76&&near<first){first=near;hit=e;miss=Math.sqrt(err)}
       if(e.team===m.team&&err<=380&&near<first+15)return;
     }
     if(hit){
       if(hit.team===m.team||miss>15.8)return;
       if(hit.shield>time+.05&&dist(m,hit)>85&&s.remaining>3)return;
       let v=(now?3300:464)-delta*(now?260:58)-miss*(now?23:6)-(q.d+first)*.067-j*10;
       if(hit.weapon==='laser')v+=now?420:75;
       if(hit.shield>time)v*=.46;
       if(v>best){best=v;shot={a,v,laser:true,now}}
       return;
     }
   }
 }
 if(lock!==null)ray(lock);
 for(let e of foes){
   let a=ang(m,e);
   ray(a);
   let dt=clamp(Math.abs(wrap(a-m.angle))/3.84,.017,.1)*.52;
   ray(Math.atan2(e.y+e.vy*dt-m.y,e.x+e.vx*dt-m.x));
 }
 if(best<3350)laserAngles(s,m,foes,ray,warning);
 if(best<3150){
   let fan=loadLevel===2?5:loadLevel?8:12;
   for(let j=-fan;j<=fan;j++)ray(m.angle+j*.3828/fan);
   for(let i=0;i<foes.length&&i<(loadLevel?1:2)&&best<3010;i++)banks(m,foes[i],1140,ray,14);
   let n=loadLevel===2?4:loadLevel?8:warning?10:16;
   if(best<2800)for(let i=0;i<n;i++)ray(-PI+(i+(s.tick%5)*.2)*TAU/n);
 }
 if(best<3290&&refine.length){
   propose=false;
   refine.sort((p,q)=>p.c-q.c);
   let prev=-10;
   for(let k=0;k<refine.length&&k<10;k++){
      let b=refine[k].b;
      if(Math.abs(b-prev)>.001)ray(b);
      prev=b;
   }
 }
 lock=shot?shot.a:null;
 return shot;
}
// 目标连续匀速时逐渐放宽预判时间，遇墙则缩短。
const track=[];
let sweepAngle=null;
function trackEnemies(foes){
 for(let e of foes){
   let t=track[e.id];
   if(!t){t=track[e.id]={x:e.x,y:e.y,vx:0,vy:0,steady:0}}
   let vx=10*(e.x-t.x),vy=10*(e.y-t.y);
   if(sq(vx-t.vx)+sq(vy-t.vy)<625)t.steady=Math.min(12,t.steady+1);
   else t.steady=0;
   t.vx=vx;t.vy=vy;t.x=e.x;t.y=e.y;
 }
}
function forecast(api,m,e){
 let t=track[e.id];
 let vx=t.vx*.55+.45*e.vx,vy=t.vy*.55+.45*e.vy;
 let dx=e.x-m.x,dy=e.y-m.y,r2=dx*dx+dy*dy;
 let g=Math.max(1000,19600-vx*vx-vy*vy),dot=dx*vx+dy*vy;
 let time=(Math.sqrt(dot*dot+g*r2)+dot)/g;
 let dt=clamp(time-.065,0,.32+Math.min(t.steady,5)*.11);
 if(vx*vx+vy*vy<270)dt=0;
 for(let i=0;i<3&&dt>.02;i++){
   if(api.clear(e.x,e.y,e.x+dt*vx,e.y+dt*vy,14.25))break;
   dt*=.55;
 }
 return {x:e.x+dt*vx,y:e.y+dt*vy,wait:dt,enemy:e};
}
// 减少远距离盲射，把弹位和冷却留给抢补给、贴身截击和决赛圈。
function aim(s,api,m,foes,warn){
 let spread=m.weapon==='spread';
 if(m.ammo<(spread?3:1)||m.cooldown>.20||!foes.length||dist(foes[0],m)>655)return null;
 let goalRace=goal&&goal.type&&dist(m,goal)<410;
 let near=dist(foes[0],m);
 if(near>(s.time>38?320:spread?185:m.shield>.8?242:160))return null;
 if((goalRace||warn)&&near>94&&m.shield<1.0&&s.time<37)return null;
 let soon=s.time>39&&dist(m,C)<115;
 let predictions=[];
 for(let e of foes)if(dist(e,m)<656)predictions.push(forecast(api,m,e));
 let best=s.time>39?14:goalRace?46:33,shot=null;
 function ray(a){
   a=wrap(a);
   let delta=Math.abs(wrap(a-m.angle));
   if(delta>1.7&&!soon)return;
   let line=api.trace(m.x,m.y,a,648,9);
   if(line.length<2||line[1].d<19.5)return;
   let max=0,eff=0;
   for(let i=1;i<line.length;i++){
     let q=line[i-1],r=line[i],l=r.d-q.d;
     if(l<.002)continue;
     let u=(r.x-q.x)/l,v=(r.y-q.y)/l;
     if(i>1&&q.d<110){
       let z=clamp((m.x-q.x)*u+(m.y-q.y)*v,0,l);
       if(sq(m.x-q.x-u*z)+sq(m.y-q.y-v*z)<sq(25)&&q.d+z<86)return;
     }
     for(let p of predictions){
       let e=p.enemy;
       let x=p.x-q.x,y=p.y-q.y,j=clamp(x*u+y*v,0,l);
       let offset=sq(x-u*j)+sq(y-v*j);
       let t=clamp((e.x-q.x)*u+(e.y-q.y)*v,0,l);
       let center=sq(e.x-q.x-u*t)+sq(e.y-q.y-v*t);
       if(offset>sq(21)&&center>sq(17.2))continue;
       let still=center<offset;
       let d=q.d+(still?t:j);
       let v1=154/(1+d/106)-Math.sqrt(Math.min(offset,center))*1.03;
       if(still&&p.wait>.18)v1*=.78;
       if(e.weapon==='laser')v1+=13;
       if(d<80)v1+=23;
       if(spread&&d<210)v1+=14;
       if(track[e.id].steady>5&&p.wait===0)v1+=10;
       if(soon)v1+=12;
       if(v1>max){max=v1;eff=d}
     }
   }
   let score=max-delta*(goalRace?22:10)-(delta>.384?6:0);
   if(eff<(s.time>38?445:spread?300:250)&&score>best){
     best=score;shot={a,v:score,d:eff};
   }
 }
 if(sweepAngle!=null)ray(sweepAngle);
 for(let p of predictions){
   ray(ang(m,p.enemy));
   if(p.wait>.02)ray(ang(m,p));
 }
 let n=loadLevel===2?3:warn?4:6;
 for(let j=-n;j<=n;j++)ray(m.angle+(j+((s.tick%3)-1)*.27)*(.38/n));
 if((s.time>37||near<168)&&best<49&&predictions.length)banks(m,predictions[0].enemy,635,ray,10);
 if((soon||best<23&&!goalRace)&&!warn&&!loadLevel){
   for(let j=0;j<7;j++)ray(m.angle+((s.tick*7+j)*.389)%TAU-PI);
 }
 sweepAngle=shot?shot.a:null;
 return shot;
}
// 按转向帧重算发射点，逐发筛查散射弹的近距离回弹风险。
function safeLaunch(s,api,m,cmd,walls,launch){
 if(!cmd.fire)return true;
 let a=cmd.angle,turn=Math.abs(wrap(a-m.angle));
 if(turn>.3841||m.cooldown>.1001)return false;
 if(m.weapon==='laser'){
   // 擦边命中时对手可能挪开，继续检查后续光路的误伤与自伤风险。
   let p=api.trace(m.x,m.y,Math.round(a*1e4)*.0001,1152,3);
   let t=Math.max(1,Math.ceil(turn/.064),Math.round(m.cooldown*60))/60;
   for(let i=1;i<p.length;i++){
     let r=p[i-1],z=p[i],l=z.d-r.d;
     if(l<.001)continue;
     let ux=(z.x-r.x)/l,uy=(z.y-r.y)/l,block=1e5,ally=1e5;
     for(let e of s.tanks)if(e.alive&&(i>1||e.id!==m.id)){
       let x=e.x-r.x,y=e.y-r.y,z=clamp(x*ux+y*uy,0,l);
       let err=Math.sqrt(sq(x-z*ux)+sq(y-z*uy));
       if(e.team===m.team&&err<17.6+(e.id===m.id?0:t*108))ally=Math.min(ally,z);
       if(e.team!==m.team&&err+t*108<17.25)block=Math.min(block,z);
     }
     if(ally<1e5&&ally<block+16)return false;
     if(block<1e5)return true;
   }
   return true;
 }
 let frames=clamp(Math.max(Math.ceil(turn/.064),Math.round(m.cooldown*60)),1,6);
 let x=m.x,y=m.y,h=m.angle;
 for(let i=0;i<frames;i++){
    h+=clamp(wrap(a-h),-.064,.064);
    let dx=1.8*cmd.move*Math.cos(h),dy=1.8*cmd.move*Math.sin(h);
    for(let w of walls){
      if(y>w.u+.001&&y<w.d-.001){if(x<=w.l+.001&&x+dx>w.l)dx=w.l-x; if(x>=w.r-.001&&x+dx<w.r)dx=w.r-x}
      if(x+dx>w.l+.001&&x+dx<w.r-.001){if(y<=w.u+.001&&y+dy>w.u)dy=w.u-y; if(y>=w.d-.001&&y+dy<w.d)dy=w.d-y}
    }
    x+=dx;y+=dy;
 }
 let friends=s.tanks.filter(t=>t.alive&&t.team===m.team&&t.id!==m.id);
 for(let off of (m.weapon==='spread'?[0,.19,-.19]:[0])){
   let core=s.time>36&&dist(m,C)<105;
   let tr=api.trace(x,y,a+off,friends.length?520:core?286:115,6);
   if(tr.length<2)continue;
   if(tr[1].bounce&&tr[1].d<(cmd.move>0?36:22))return false;
   for(let j=1;j<tr.length;j++){
     let q=tr[j-1],t=tr[j],l=t.d-q.d;
     if(l<.01)continue;
     let u=(t.x-q.x)/l,v=(t.y-q.y)/l;
     if(j>1&&q.d<85){
       let r=clamp((x-q.x)*u+(y-q.y)*v,0,l);
       let d2=sq(q.x+r*u-x)+sq(q.y+r*v-y);
       if(q.d+r<69&&d2<sq(24))return false;
       if(cmd.move>0&&q.d+r<95&&d2<sq(30))return false;
     }
     // 最后一段退路有限。若未瞄准近敌，排除短时间绕回当前掩体的炮弹。
     if(core&&j>1&&q.d<265&&(!launch||launch.d>89||off!==0)){
       let r=clamp((x-q.x)*u+(y-q.y)*v,0,l),d=q.d+r;
       if(d<140*s.remaining&&d<264&&sq(q.x+u*r-x)+sq(q.y+v*r-y)<sq(d<158?24:18))return false;
     }
     for(let t of friends){
       let r=clamp((t.x-q.x)*u+(t.y-q.y)*v,0,l);
       if(sq(q.x+r*u-t.x)+sq(q.y+r*v-t.y)<sq(24))return false;
     }
   }
 }
 return true;
}
// 弹幕或激光密集时优先保留来弹预测，削减射线与机动采样。
let loadLevel=0;

function decide(s, api) {
 let m=s.me,foes=s.tanks.filter(e=>e.alive&&e.team!==m.team);
 foes.sort((a,b)=>dist(m,a)-dist(m,b));
 let nlaser=foes.reduce((n,e)=>n+(e.weapon==='laser'?1:0),0);
 let crowded=s.bullets.length+(nlaser>1?3:0)+(nlaser&&m.weapon==='laser'?7:0)+(!grid&&s.bullets.length>0?5:0);
 loadLevel=crowded>=12?2:crowded>=7?1:0;
 if(!grid)makeGrid(s);
 if(!foes.length)return {angle:m.angle,move:0,fire:false};
 trackEnemies(foes);
 let warn=warning(s,api,m,foes);
 let g=navigate(s,api,m,foes,warn),b=clouds(s,api,m);
 let arm=m.weapon==='laser',soonLaser=!arm&&s.items.some(it=>it.type==='laser'&&dist(it,m)<92);
 let shot=arm?laserAim(s,api,m,foes,warn):soonLaser?null:aim(s,api,m,foes,warn);
 let A=ang(m,g),d0=dist(m,g),best=-1e9,cmd={angle:m.angle,move:0,fire:false};
 let walls=[];
 let steps=Math.max(b.last,s.time>29?8:warn||foes.length&&dist(m,foes[0])<225?6:4);
 let span=10.8*steps;
 for(let w of box)if(m.x>=w.l-span&&m.x<=w.r+span&&m.y>=w.u-span&&m.y<=w.d+span)walls.push(w);
 let threat=foes[0],range=threat?dist(threat,m):2000;
 let face=threat?ang(m,threat):A;
 let aimWeight=arm||soonLaser?(range<390?12:6):(range<190?7:range<400?2:.4);
 if(s.time>43.5)aimWeight*=.25;
 let caution=range<225&&m.shield<1.3&&m.weapon!=='laser'&&s.time<40;
 let urgency=1+(s.time>28 ? 0.38:0)+panic*2.1+(s.time>43?1:0);
 let loot=goal&&goal.type&&s.time<37?goal:null;
 let hurry=loot&&dist(m,loot)<395;
 if(hurry)urgency*=1.82;
 let prize=loot&&dist(m,loot)<110?loot:null;
 let dangerItem=m.weapon==='laser'?s.items.find(t=>t.type==='spread'&&dist(t,m)<88):null;
 let cruise=steps===4&&d0>36;
 let back=null,alt=-1e9,closest=0;
 // 对手贴身且即将对准时，第一发可能在下次决策前到达。
 let muzzle=null;
 if(range<104&&m.shield<.36&&s.time>36&&threat.cooldown<.21&&threat.ammo>0&&threat.weapon!=='laser'&&api.clear(threat.x,threat.y,m.x,m.y,3)){
   let a=ang(threat,m);
   let gap=Math.max(0,Math.abs(wrap(a-threat.angle))-(threat.weapon==='spread'?.19:0));
   if(gap<1.04)muzzle={x:Math.cos(a),y:Math.sin(a),wait:Math.max(threat.cooldown,gap/3.84)};
 }
 // 对候选命令滚动模拟。分开计算出圈、子弹、敌激光和行程收益，护盾不减免出圈。
 function test(a,v,fire,brake=0){
   let x=m.x,y=m.y,h=m.angle,pen=0,near=0,far=0,scare=0,ex=0,zone=0,take=0,guard=false,swap=false;
   for(let k=1;k<=steps;k++){
     let da=clamp(wrap(a-h),-.384,.384);
     let speed=k<=brake||!brake?10.8*v:0;
     let dx=speed*Math.cos(h+da*.58),dy=speed*Math.sin(h+da*.58); h=wrap(h+da);
     for(let w of walls){
       if(y>w.u+.001&&y<w.d-.001){if(x<=w.l+.001&&x+dx>w.l)dx=w.l-x; if(x>=w.r-.001&&x+dx<w.r)dx=w.r-x}
       if(x+dx>w.l+.001&&x+dx<w.r-.001){if(y<=w.u+.001&&y+dy>w.u)dy=w.u-y; if(y>=w.d-.001&&y+dy<w.d)dy=w.d-y}
     }
     x+=dx;y+=dy;
     if(prize&&!take&&sq(prize.x-x)+sq(prize.y-y)<552){
       take=46-k*4;
       guard=prize.type==='shield';
     }
     if(dangerItem&&sq(dangerItem.x-x)+sq(dangerItem.y-y)<650)swap=true;
     let bx=b[k];
     for(let j=0;j<bx.length;j+=2){
        let d2=sq(bx[j]-x)+sq(bx[j+1]-y);
        if(d2<1600){let d=Math.sqrt(d2);pen=Math.max(pen,((d<19?1900:0)+sq(40-d)*.6)*(1-k*.078)*(guard ? 0.06:1))}
     }
     if(s.time>29&&sq(x-640)+sq(y-320)>sq(Math.max(0,(s.remaining-k*.1)*46-.3)))zone+=k===1?17000:k===2?4100:k<5?800:240;
     if(warn&&!guard&&(k===1||k===3||k===6&&loadLevel<2))ex+=exposure(api,warn,x,y,k)*(k===1?1:k===3 ? 0.87:.51);
     if(caution&&(!prize||prize.type!=='shield')&&(k===3||k===6)){
       let rr=Math.sqrt(sq(x-threat.x)+sq(y-threat.y));
       scare=Math.max(scare,Math.max(0,148-rr)*(threat.shield>.6?1.4:.85));
     }
     if(muzzle&&k<=4&&!guard){
       let dx=x-threat.x,dy=y-threat.y,side=Math.abs(dx*muzzle.y-dy*muzzle.x);
       let along=dx*muzzle.x+dy*muzzle.y;
       let gap=along-(k*.1-muzzle.wait)*140;
       if(gap<35&&gap> -28&&side<26)scare=Math.max(scare,(26-side)*Math.min(13,(35-gap)*.51)*(1-k*.115));
     }
     if(k<=4){
       let prog=d0-Math.sqrt(sq(x-g.x)+sq(y-g.y));
       if(k===1)near=prog;
       far=Math.max(far,prog);
     }
   }
   let u=urgency*(near*2.2+far*.63)-pen*(m.shield>.85 ? 0.14:1)-scare-ex*(1-.967*panic)-zone+take-(swap&&panic<.4?85:0);
   if(v*lastDrive<0&&d0>20)u-=2.25;
   if(blocked&&d0>20)u-=Math.abs(wrap(a-h))*.48;
   u-= Math.abs(wrap(a-face))*aimWeight;
   if(!fire&&u>alt){alt=u;back={angle:wrap(a),move:v,fire:false}}
   if(fire)u+=shot.v*(muzzle&&shot.d<62&&Math.abs(wrap(a-m.angle))<.384?1.53:1)*(!shot.laser&&shot.d>s.remaining*140+17 ? 0.04:1)*(hurry&&!shot.laser ? 0.71:1)*((!shot.laser&&s.time>30&&dist(m,C)>140)?1-panic*.84:1);
   if(u>best){closest=pen;best=u;cmd={angle:wrap(a),move:v,fire:!!fire}}
 }
 for(let v of [-1,1]){
   test(v>0?A:wrap(A+PI),v,false);
   if(cruise||loadLevel===2){
     for(let i=-1;i<=1;i++)test(wrap(m.angle+i*.384),v,false);
   }else if(loadLevel){for(let i of [-3,-1,0,1,3])test(wrap(m.angle+i*.39),v,false)}else for(let i=-4;i<=4;i++)test(wrap(m.angle+i*.39),v,false);
   if((arm||soonLaser)&&loadLevel<2)test(face,v,false);
   if(shot&&!shot.laser)test(shot.a,v,true);
   if(d0<18)test(v>0?A:wrap(A+PI),v*Math.min(.98,d0/10.8),false);
 }
 test(shot?shot.a:face,0,!!shot);
 test(A,0,false);
 // 退路受限时，补测移动两步后刹车和半速挪车。每轮只执行首条指令。
 if(closest>88&&!loadLevel&&!warn&&m.shield<.7){
    for(let v of [-1,1]){
      for(let off of [-.75,0,.75])test(wrap(m.angle+off),v,false,2);
      test(m.angle,.45*v,false);
    }
 }
 if(Math.abs(m.vx)+Math.abs(m.vy)<2)still++;else still=0;
 if(shot&&shot.laser&&!shot.now)cmd.fire=false;
 if(!safeLaunch(s,api,m,cmd,walls,shot)){
   if(back&&m.cooldown<.1001&&Math.abs(wrap(cmd.angle-m.angle))<=.3841)cmd=back;
   cmd.fire=false;
 }
 if(!Number.isFinite(cmd.angle)||!Number.isFinite(cmd.move))return {angle:m.angle,move:0,fire:false};
 lastDrive=cmd.move;
 return cmd;
}
