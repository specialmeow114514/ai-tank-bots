// Sonnet  ·  弹道擂台 v4 无圈加时  ·  04
// 四车混战优先保命。激光与护盾决定交战距离，敌我身份由 team 确定。
// 每拍先选路与试射，再用同一个运动搜索比较开火和不开火的退路。
// 本文件独立运行，所有持久状态只在当前对局中有效。
const PI=Math.PI,TAU=PI*2,cos=Math.cos,sin=Math.sin,abs=Math.abs,min=Math.min,max=Math.max,sqrt=Math.sqrt;
const wrap=a=>a>PI?a-TAU:a< -PI?a+TAU:a;
const clamp=(x,l,h)=>max(l,min(h,x));
const dist=(x,y)=>sqrt(x*x+y*y);
const D=(a,b)=>dist(a.x-b.x,a.y-b.y);
const aim=(a,b)=>Math.atan2(b.y-a.y,b.x-a.x);
let G,H,V,C,R,N,S,P,B,T,center;
let prev,stuck=0,loot,tracks=[],home;
function init(s){
 G=s.rules;C=G.cols;R=G.rows;S=G.cell;P=C+1;N=C*R;
 B=G.wall*.5+G.shellRadius;T=G.radius+G.wall*.5;
 center={x:G.width*.5,y:G.height*.5};
 V=new Uint8Array(P*(R+1));H=new Uint8Array(P*(R+1));
 for(let w of s.walls){
    let x=Math.round(w[0]/S),y=Math.round(w[1]/S),a=Math.round(w[2]/S),b=Math.round(w[3]/S);
    if(x===a)for(let j=y;j<b;j++)V[j*P+x]=1;
    else for(let i=x;i<a;i++)H[y*P+i]=1;
 }
}
function cellMid(id){return {x:(id%C+.5)*S,y:(Math.floor(id/C)+.5)*S}}
function blocked(x,y){
 const r=T-.001,l=Math.floor((x-r)/S),u=Math.floor((x+r)/S),t=Math.floor((y-r)/S),b=Math.floor((y+r)/S);
 return (l!==u&&(V[t*P+u]||V[b*P+u]))||(t!==b&&(H[b*P+l]||H[b*P+u]));
}
function route(api,m,t){
 if(D(m,t)<1||api.clear(m.x,m.y,t.x,t.y,14.39))return {p:t,d:D(m,t)};
 let path=api.path(m.x,m.y,t.x,t.y),p=m,w=null,d=0;
 for(let q of path){d+=D(p,q);p=q;if(!w&&D(m,q)>3)w=q;}
 d+=D(p,t);
 if(!w)w=t;
 return {p:w,d};
}

// 镜像法生成一跳的解析解。仅在对应反射点确有墙时，再用裁判弹道验证。
function mirrors(m,p,reach,send){
 const dx=p.x-m.x,dy=p.y-m.y;
 let from=max(0,Math.ceil(((m.x+p.x-reach)*.5-B)/S)),to=min(C,Math.floor(((m.x+p.x+reach)*.5+B)/S));
 for(let i=from;i<=to;i++){
    let x=i*S;
    x+=x<m.x?B:-B;
    if((x-m.x)*(x-p.x)<=0)continue;
    let vx=2*x-m.x-p.x;
    if(vx*vx+dy*dy>reach*reach)continue;
    let y=m.y+(x-m.x)*dy/vx;
    if(!V[((y+B)/S|0)*P+i]&&!V[((y-B)/S|0)*P+i])continue;
    send(Math.atan2(dy,vx),reach);
 }
 from=max(0,Math.ceil(((m.y+p.y-reach)*.5-B)/S));to=min(R,Math.floor(((m.y+p.y+reach)*.5+B)/S));
 for(let j=from;j<=to;j++){
    let y=j*S;
    y+=y<m.y?B:-B;
    if((y-m.y)*(y-p.y)<=0)continue;
    let vy=2*y-m.y-p.y;
    if(vy*vy+dx*dx>reach*reach)continue;
    let x=m.x+(y-m.y)*dx/vy;
    if(!H[j*P+((x+B)/S|0)]&&!H[j*P+((x-B)/S|0)])continue;
    send(Math.atan2(vy,dx),reach);
 }
}

// 敌方激光没有飞行时间。提前撤出射界，尽量将厚墙留在双方之间。
// 敌车对准一处反射角的最早时间，以及该束射线在本车附近的线段。
function beamNet(s,api,m,ls){
  let probes=0,budget=s.bullets.length>9?41:ls.length>1?92:m.weapon==='laser'?56:95;
  for(let g of ls){
     let e=g.f,rays=g.rays=[];
     if(e.ammo<1||g.dist>1155)continue;
     let cap=min(budget,probes+(ls.length>1?53:budget)),o=e,delay=0;
     function cast(a){
       if(probes>=cap)return;
       let lag=max(delay,e.cooldown,abs(wrap(a-e.angle))/3.84);
       if(lag>.6)return;
       probes++;
       const path=api.trace(o.x,o.y,a,G.laserRange,3);
       for(let j=1;j<path.length;j++){
          const p=path[j-1],q=path[j],l=q.d-p.d;
          if(l<1||q.d<g.dist-63)continue;
          const u=(q.x-p.x)/l,v=(q.y-p.y)/l;
          let dx=m.x-p.x,dy=m.y-p.y,d=clamp(dx*u+dy*v,0,l);
          if(dist(dx-u*d,dy-v*d)<75)rays.push({x:p.x,y:p.y,u,v,l,lag});
       }
     }
     // 从当前炮口和预计驶出拐角的位置分别投射。优先覆盖一拍内可转到的角度。
     cast(aim(e,m));mirrors(e,m,1100,cast);
     for(let j=0;j<37;j++)cast(e.angle+Math.ceil(j*.5)*(j%2?1:-1)*.0245);
     for(let j=0;j<16;j++)cast(e.angle+(j%2?1:-1)*(.46+Math.floor(j*.5)*.065));
     if(D(g.p,e)>6&&probes<cap){
       o=g.p;delay=.19;
       cast(aim(o,m));mirrors(o,m,1010,cast);
       for(let j=0;j<24;j++)cast(e.angle+Math.ceil(j*.5)*(j%2?1:-1)*.0465);
     }
     for(let j=0;j<22;j++)cast(e.angle+(j%2?1:-1)*(.56+Math.floor(j*.5)*.112));
     if(rays.length>24){rays.sort((a,b)=>a.lag-b.lag);rays.length=24;}
  }
}
function beamCost(g,x,y,dt){
  let cost=0;
  for(let r of g.rays){
     let dx=x-r.x,dy=y-r.y,k=clamp(dx*r.u+dy*r.v,0,r.l);
     let d=dist(dx-k*r.u,dy-k*r.v);
     if(d>36)continue;
     let lag=r.lag-dt;
     let weight=lag<.022?510:lag<.122?305:lag<.26?163:64;
     cost=max(cost,weight*clamp((36-d)*.058,0,1)+max(0,26-d)*2.65);
  }
  return cost;
}
let hide=null;
function armed(s,m,foes){
 if(m.shield>.36)return [];
 let arr=[];
 for(let f of foes){
   let has=f.weapon==='laser';
   if(!has)for(let it of s.items)if(it.type==='laser'&&D(it,f)<145&&D(it,m)>D(it,f)+5)has=true;
   if(!has||D(m,f)>1170)continue;
   let p=forecast(f,.23);
   arr.push({f,p,dist:D(f,m),gap:abs(wrap(aim(f,m)-f.angle)),now:f.cooldown<.18&&f.ammo>0});
 }
 return arr;
}

function cover(s,api,m,danger,foes){
 const front=danger[0],f=front.f;
 if(hide&&hide.uid===f.id&&s.tick-hide.tick<7&&D(m,hide)>22)return hide;
 const radius=G.width*.49;
 let best=-1e6,point=null;
 const u=aim(f,m);
 for(let j=-5;j<=5;j++){
    let a=u+j*.52;
    for(let length of [142,338]){
       let p={x:clamp((.5+Math.floor((m.x+length*cos(a))/S))*S,S*.5,G.width-S*.5),y:clamp((.5+Math.floor((m.y+length*sin(a))/S))*S,S*.5,G.height-S*.5)};
       let d=D(m,p),dc=D(center,p);
       if(d<12)continue;
       let score=-d*.47-max(0,dc-radius)*2;
       for(let g of danger){
          let da=D(g.f,p);
          score+=min(570,da);
          if(api.clear(g.f.x,g.f.y,p.x,p.y,3))score-=345;
       }
       for(let e of foes)score-=max(0,165-D(e,p));
       if(score<best)continue;
       let r=route(api,m,p);
       score-=(r.d-d)*1.28;
       if(api.clear(r.p.x,r.p.y,f.x,f.y,3))score-=108;
       if(score>best){best=score;point=p;}
    }
 }
 hide=point||m;
 hide={x:hide.x,y:hide.y,tick:s.tick,uid:f.id};
 return hide;
}

let pivot=null,lastFire=-100;
// 持枪对峙时在敌车周围找能直射的侧翼落点。路线过久无效便重新换边。
function flank(s,api,m,f){
 if(pivot&&pivot.id===f.id&&s.tick-pivot.tick<24&&D(f,pivot.enemy)<58&&D(m,pivot.p)>14)return pivot.p;
 let pick=null,high=-1e6;
 for(let j=0;j<16;j++){
   let a=aim(f,m)+j*PI/8;
   for(let r of [161,221]){
     let x=f.x+cos(a)*r,y=f.y+sin(a)*r;
     if(x<T||y<T||x>G.width-T||y>G.height-T||blocked(x,y))continue;
     let p={x,y};
     if(D(m,p)<24||!api.clear(x,y,f.x,f.y,3))continue;
     let u=route(api,m,p);
     let v=-u.d-abs(r-175)*.52+min(D(f,u.p),175)*.8;
     if(pivot&&D(p,pivot.p)<65)v-=180;
     if(v>high){high=v;pick=p;}
   }
 }
 if(!pick)return f;
 pivot={id:f.id,enemy:{x:f.x,y:f.y},tick:s.tick,p:pick};
 return pick;
}
function drivePlan(s,api,m,foes,foe,danger){
 const duel=foes.length===1,close=D(m,foe);
 // 单挑中，对长期持有激光的敌车先隔墙找跳弹角度，给最后接近留出时间。
 const pin=duel&&foe.weapon==='laser'&&m.weapon!=='laser'&&m.shield<.36&&tracks[foe.id].held>215&&s.idle>22&&s.remaining>5.5;
 let score=0,dest=null,way=null,urgency=0;
 if(s.items.length){
    for(let it of s.items){
       let val=it.type==='laser'?(m.weapon==='laser'?0:1250):it.type==='shield'?(m.shield>4?210:1010):
              m.weapon==='normal'&&m.ammo>=3?(s.time>29?885:220):0;
       if(!val)continue;
       if(s.tanks.some(a=>a.alive&&a.team===m.team&&a.id!==m.id&&D(a,it)+15<D(m,it)))continue;
       if(danger.length){
          if(it.type==='spread')continue;
          for(let g of danger){
             if(D(g.f,it)<D(g.f,m)-70)val-=350;
             if(D(g.f,it)<320&&D(m,it)>165)val-=390;
             if(api.clear(g.f.x,g.f.y,it.x,it.y,3))val-=345;
          }
       }
       if(loot&&D(loot,it)<1)val+=62;
       if(val-D(m,it)<score)continue;
       const r=route(api,m,it);
       val-=r.d;

       if(val<score)continue;
       for(let f of foes){
          if(D(f,it)>r.d+85)continue;
          let dif=route(api,f,it).d-r.d;
          if(dif< -58)val-=1450;
          else if(dif<85)val-=max(0,(65-dif)*3);
       }
       if(val>score){score=val;dest=it;way=r;}
    }
 }
 loot=dest;
 if(dest)urgency=dest.type==='spread'?.85:2.95;
 else if(pin){
    const open=api.clear(m.x,m.y,foe.x,foe.y,G.shellRadius);
    dest=!open&&close<425&&s.tick-lastFire>12?flank(s,api,m,foe):foe;
    way=route(api,m,dest);
    urgency=dest!==foe?3.75:close>199?2.85:close>159?1.7:.14;
 }else if(danger.length&&m.weapon!=='laser'&&s.remaining>14){
    dest=cover(s,api,m,danger,foes);way=route(api,m,dest);urgency=1.5;
 }else if(duel||m.shield>1.6||m.weapon==='laser'||s.time>27){
    let cost=1e6;
    for(let f of foes){
       let r=route(api,m,f);
       let v=r.d+(f.shield>1?170:0);
       if(v<cost){way=r;dest=f;cost=v;}
    }
    urgency=m.weapon==='laser'?1.65:m.shield>1.3?2.2:duel?1.38:.98;
  }else if(!duel){
    // 留在有墙体分隔的一侧，避免拿普通炮去争已经落后的补给。
    if(!home||s.tick-home.tick>17||D(home,foe)<180){
       let high=-1e9;
       for(let i=0;i<N;i+=3){
          let p=cellMid(i),d=D(m,p),dc=D(p,center);
          if(d>370||dc>G.width*.41)continue;
          let gap=620;
          for(let f of foes)gap=min(gap,D(f,p));
          let value=min(498,gap)-dc*.41-d*.49;
          if(value<high)continue;
          if(api.clear(p.x,p.y,foe.x,foe.y,3))value-=113;
          let r=route(api,m,p); value-=(r.d-d)*.65;
          if(value>high){high=value;home=p;}
       }
       home=home||{x:m.x,y:m.y};home.tick=s.tick;
    }
    if(D(m,home)>20){dest=home;way=route(api,m,dest);urgency=.87;}
 }
 const hunt=!loot&&dest&&dest.id!=null;
 let wp=way?way.p:m;
 let p=hunt&&duel&&!pin?clamp(s.idle/65,0,1):0;
 if(D(m,wp)<3)urgency=0;
 return {wp,urgency:urgency+p*1.65,a:aim(m,wp),d:D(m,wp),hunt,p,pin:pin&&!loot};
}

// 按每三帧采样一次。只保留本车能在该时刻抵达的轨迹部分。
function addPath(rays,line,m,start,skip,id){
 for(let j=1;j<line.length;j++){
    const l=line[j-1],r=line[j];
    if(skip&&j===1||r.d<=l.d)continue;
    const dx=(r.x-l.x)/(r.d-l.d),dy=(r.y-l.y)/(r.d-l.d);
    let end=min(24,Math.floor((r.d+start+.0001)/7));
    for(let k=max(1,Math.floor((l.d+start)/7)+1);k<=end;k++){
       let x=l.x+dx*(k*7-l.d-start),y=l.y+dy*(k*7-l.d-start);
       if(dist(x-m.x,y-m.y)>29+k*5.4)continue;
       if(!rays[k])rays[k]=[];
       rays[k].push(x,y,id);
       rays.first=min(rays.first,k);
    }
 }
}

function bulletMap(s,api,m){
 let rays=[];rays.first=99;
 for(let b of s.bullets){
   if(D(m,b)>328||b.life<=0)continue;
   const path=api.trace(b.x,b.y,Math.atan2(b.vy,b.vx),min(169,b.life*140),max(0,10-b.bounces));
   addPath(rays,path,m,0,b.owner===m.id&&b.bounces===0,b.id);
 }
 return rays;
}

function updateTracks(s,foes){
 for(let e of foes){
    let old=tracks[e.id];
    let vx=old?(e.x-old.x)*10:e.vx,vy=old?(e.y-old.y)*10:e.vy;
    tracks[e.id]={held:e.weapon==='laser'?(old?old.held:0)+1:0,x:e.x,y:e.y,vx:old?vx*.63+old.vx*.37:vx,vy:old?vy*.63+old.vy*.37:vy};
 }
}

// 将敌方近期速度投影到通道内。转角以后的速度不确定，远射缩短提前量。
function forecast(f,dt){
 let t=tracks[f.id],x=f.x,y=f.y;
 const steps=dt>.32?4:dt>.16?2:1;
 let dx=t.vx*dt/steps,dy=t.vy*dt/steps;
 for(let i=0;i<steps;i++){
    if(!blocked(x+dx,y))x+=dx;else dx=0;
    if(!blocked(x,y+dy))y+=dy;else dy=0;
 }
 return {x,y};
}

// 激光：按本拍实际可旋转的角度排优先级，三次反射以内的偏差反投影到炮口。
let beamLock;
function findBeam(s,api,m,foes){
 if(!m.ammo||m.cooldown>.39)return null;
 const busy=s.bullets.length>9,limit=busy?62:99;
 const visited=Object.create(null),fine=[];
 let best=null,score=-1e4,n=0,search=true;
 function check(a){
    let code=Math.round(wrap(a)*1e4);
    if(visited[code]||n>=limit)return;
    n++;visited[code]=1;a=code/1e4;
    let turn=abs(wrap(a-m.angle)),dt=max(.01667,Math.ceil(turn/.064-.00001)/60,m.cooldown);
    let now=turn<.38392&&m.cooldown<.10001;
    let path=api.trace(m.x,m.y,a,G.laserRange,3);
    for(let j=1;j<path.length;j++){
       let l=path[j-1],r=path[j],len=r.d-l.d;
       if(len<.001)continue;
       let ux=(r.x-l.x)/len,uy=(r.y-l.y)/len,first=1e6,hit=null,error=30,base=30;
       for(let e of s.tanks){
          if(!e.alive||e.id===m.id&&j===1)continue;
          let dx=e.x-l.x,dy=e.y-l.y;
          let t=clamp(dx*ux+dy*uy,0,len),d0=dist(dx-ux*t,dy-uy*t);
          if(e.team===m.team){
             if(d0<(e.id===m.id?18:28)&&t-19<first){hit=e;first=t-19;}
             continue;
          }
          if(d0>92)continue;
          let time=min(.087,dt*.63);
          dx+=e.vx*time;dy+=e.vy*time;
          let h=clamp(dx*ux+dy*uy,0,len),err=dist(dx-ux*h,dy-uy*h);
          if(search&&j>1&&err>4&&err<68&&h>0&&h<len&&fine.length<38){
             let a1=wrap(a+Math.atan2((j%2?1:-1)*(ux*dy-uy*dx),l.d+h));
             fine.push({a:a1,w:abs(wrap(a1-m.angle))+err*.009+(e.shield>.2?.9:0)});
          }
          if(err>17.39)continue;
          let begin=h-sqrt(max(0,302.76-err*err));
          if(begin<first){hit=e;first=begin;error=err;base=d0;}
       }
       if(!hit)continue;
       if(hit.team===m.team||error>(now?15.2:16.9))return;
       const guard=hit.shield>dt+.001;
       if(guard&&D(m,hit)>65&&hit.weapon!=='laser'&&s.remaining>3)return;
       if(now&&base+dt*108>17){
         for(let k=j+1;k<path.length;k++){
            let u=path[k-1],v=path[k],z=v.d-u.d;if(z<.01)continue;
            for(let f of s.tanks)if(f.alive&&f.team===m.team){
               let x=f.x-u.x,y=f.y-u.y,bx=(v.x-u.x)/z,by=(v.y-u.y)/z;
               let q=clamp(x*bx+y*by,0,z);
               if(dist(x-q*bx,y-q*by)<(f.id===m.id?T:28))return;
            }
         }
       }
       let d=l.d+first;
       let val=(now?960:310)-turn*61-(error*4+base*2)-d*.045-(j-1)*5+(hit.weapon==='laser'?106:0)-(guard?475:0);
       if(val>score){score=val;best={a,fire:now,laser:true,spread:false,f:hit,d,bank:j-1,miss:error};}
       return;
    }
 }
 if(beamLock!=null)check(beamLock);
 for(let f of foes){
    if(D(m,f)>1170)continue;
    let a=aim(m,f),dt=clamp(abs(wrap(a-m.angle))/3.84,.017,.10);
    check(a);check(Math.atan2(f.y-m.y+f.vy*dt*.65,f.x-m.x+f.vx*dt*.65));
 }
 if(score<930){
    for(let i=-12;i<=12;i++)check(m.angle+i*.03196);
    if(score<860)for(let f of foes){
       if(D(m,f)<1130)mirrors(m,f,1120,check);
       if(n>51)break;
    }
    if(score<805){
       let k=max(8,limit-n-12);
       for(let i=0;i<k;i++)check(m.angle+.389+(i+(s.tick*.618034%1))*(TAU-.778)/k);
    }
    search=false;
    fine.sort((x,y)=>x.w-y.w);
    for(let p of fine){if(n>=limit)break;check(p.a);}
 }
 beamLock=best?best.a:null;
 return best;
}
let lock;
function targetShot(s,api,m,foes){
 if(m.weapon==='laser')return findBeam(s,api,m,foes);
 if(foes.length===1&&m.weapon==='normal'&&m.ammo<3&&D(m,foes[0])>155&&s.remaining>10&&!foes[0].shield)return null;
 if(s.items.some(t=>t.type==='laser'&&D(t,m)<74)&&D(m,foes[0])>78)return null;
 const spread=m.weapon==='spread';
 if(m.ammo<(spread?3:1)||m.cooldown>.24)return null;
 const snapBank=foes.length===1&&tracks[foes[0].id].held>202&&s.idle>21;
 const limit=snapBank?425:spread?280:340;
 const enemies=foes.filter(f=>D(m,f)<limit+28);
 if(!enemies.length)return null;
 let best=null,high=-1e5;
 let team=s.tanks.filter(f=>f.alive&&f.id!==m.id&&f.team===m.team);
 const targets=[];
 for(let f of enemies){
    let d=D(f,m),u=tracks[f.id];
    const lag=min(.1,max(m.cooldown,abs(wrap(aim(m,f)-m.angle))*.23));
    let lead=min(.67,d/158+lag*.64);
    let fast=dist(u.vx,u.vy);
    let p=forecast(f,lead);
    let alt=forecast(f,min(.85,lead+.28));
    targets.push({f,d,fast,p,alt});
 }
 function probe(a,far){
    a=wrap(a);
    let turn=abs(wrap(a-m.angle)),ready=turn<.3837&&m.cooldown<.0999;
    let ray=api.trace(m.x,m.y,a,far,5);
    for(let j=1;j<ray.length;j++){
       const l=ray[j-1],r=ray[j],len=r.d-l.d;
       if(len<.001)continue;
       const dx=(r.x-l.x)/len,dy=(r.y-l.y)/len;
       if(j>1){
          const k=clamp((m.x-l.x)*dx+(m.y-l.y)*dy,0,len);
          if(l.d+k<84&&dist(l.x+dx*k-m.x,l.y+dy*k-m.y)<19)return;
       }
       for(let ally of team){
          const k=clamp((ally.x-l.x)*dx+(ally.y-l.y)*dy,0,len);
          if(dist(l.x+dx*k-ally.x,l.y+dy*k-ally.y)<24)return;
       }
       for(let t of targets){
          let p=j>1?t.alt:t.p;
          let along=(p.x-l.x)*dx+(p.y-l.y)*dy;
          let side=(p.x-l.x)*dy-(p.y-l.y)*dx;
          let d=l.d+clamp(along,0,len);
          if(along< -16||along>len+16||d<10)continue;
          let miss=dist(side,max(0,max(-along,along-len)));
          let err=miss;
          {
             const at=clamp((t.f.x-l.x)*dx+(t.f.y-l.y)*dy,0,len);
             const offset=dist(l.x+dx*at-t.f.x,l.y+dy*at-t.f.y);
             err=min(miss,offset+min(12,t.fast*.14));
          }
          if(err>(spread?22:16.6))continue;
          let value=130-d*.227-(j-1)*11-err*1.25
                   -turn*14-(t.f.shield>.05?17:0)+(ready?13:0);
          if(d>225&&t.fast>64)value-=9;
          if(value>high){
             high=value;
             best={a,fire:ready,laser:false,spread,f:t.f,d,bank:j-1,miss:err};
          }
       }
    }
 }
 if(lock&&lock.spread===spread)probe(lock.a,limit);
 for(let t of targets){
    let a=aim(m,t.p);
    probe(a,limit);
    let diff=wrap(a-m.angle);
    if(abs(diff)>.38&&abs(diff)<.38+14/max(24,t.d))probe(m.angle+Math.sign(diff)*.381,limit);
    if(D(t.p,t.f)>9)probe(aim(m,t.f),limit);
 }
 if(!(best&&best.fire&&!best.bank)&&(snapBank||D(m,foes[0])<272)){
    // 交错采样反射角，对已找到的线路逐拍重验。
    if(snapBank)mirrors(m,targets[0].p,limit,probe);
    let turns=snapBank?50:24;
    let start=s.tick*.381966;
    start=(start-Math.floor(start))*(TAU/turns);
    for(let i=0;i<turns;i++){
       let a=wrap(m.angle+start+(i/turns-.5)*TAU);
       probe(a,snapBank?limit:285);
    }
 }
 if(best&&best.bank){
    let a=best.a;
    let adjust=min(.075,max(.007,best.miss/max(25,best.d)));
    probe(a+adjust,limit);probe(a-adjust,limit);
 }
 if(best&&high<(snapBank?-13:18))return null;
 lock=best;
 return best;
}

// 组队：给更近的队友让出补给，检查散射两翼和短时友军位置。
function friendInPath(line,allies,lag){
 for(let j=1;j<line.length;j++){
    const p=line[j-1],q=line[j],len=q.d-p.d;
    if(len<.001)continue;
    const dx=(q.x-p.x)/len,dy=(q.y-p.y)/len;
    for(let a of allies){
       let k=clamp((a.x-p.x)*dx+(a.y-p.y)*dy,0,len);
       if(dist(p.x+k*dx-a.x,p.y+k*dy-a.y)<22)return true;
       const t=min(.39,lag+(p.d+k)/140);
       let x=a.x+a.vx*t,y=a.y+a.vy*t;
       k=clamp((x-p.x)*dx+(y-p.y)*dy,0,len);
       if(dist(p.x+k*dx-x,p.y+k*dy-y)<25)return true;
    }
 }
 return false;
}

// 评分时预演转向、贴墙滑动和倒车。速度没有惯性，下一拍可以紧急反向。
function moveSearch(s,api,m,foes,plan,shot,rays,lasers){
 const allies=s.tanks.filter(a=>a.alive&&a.team===m.team&&a.id!==m.id);
 const foe=foes[0],range=D(m,foe),bearing=aim(m,foe),z=s.remaining;
 const danger=range<245,enemyAngle=wrap(foe.angle-bearing-PI);
 const los=range<330&&api.clear(m.x,m.y,foe.x,foe.y,3);
 const safe=m.shield>.45,adv=safe&&foe.shield<.3,threat=foe.weapon==='laser';
 const enemyReady=foe.ammo>=(foe.weapon==='spread'?3:1)&&foe.cooldown<.24;
 const gun=shot?shot.a:bearing;
 // 单挑中先看对方的炮口和冷却。在对方刚开火或背向时才抢进窄口。
 const duel=plan.hunt&&foes.length===1&&!adv&&!threat&&!plan.pin&&m.weapon!=='laser'&&s.remaining>9;
 const seize=duel&&foe.shield<.1&&m.ammo>=(m.weapon==='spread'?3:1)&&m.cooldown<.21&&abs(wrap(bearing-m.angle))<.89&&(!enemyReady||abs(enemyAngle)>1.03);
 const back=duel&&los&&!seize&&enemyReady&&abs(enemyAngle)<.93;
 const desired=adv?36:back?(m.cooldown>.16||!m.ammo?153:110):plan.pin?142:threat?270:foe.shield>.3?240:foes.length>1?222:118-plan.p*70;
 let urgent=plan.urgency;
 if(back&&range<151)urgent*=.34;else if(seize)urgent+=.79;
 let pressure=enemyReady&&abs(enemyAngle)<.83&&los;
 let approach=(los?1:.4)*(pressure?1.94:.94)*(adv ? .15:1);
 if(adv&&plan.d>30)approach=0;
 if(plan.hunt)approach*=1-plan.p*.92;
 if(plan.pin)approach=2.36;
 if(back)approach=2.22;else if(seize)approach=0;
 if(loot&&range>105)approach*=.46;
 const contact=range<150?foe:null;
 let options=[];
 function option(a,v,shoot=false){
   a=wrap(a);
   for(let opt of options)if(abs(wrap(opt.a-a))<.015&&v===opt.v&&opt.fire===shoot)return;
   options.push({a,v,fire:shoot});
 }
 let go=plan.a;
 if(urgent){
    option(go,1);option(go+PI,-1);
    if(plan.d<12)option(go,.48);
    option(go,0);option(go+PI,0);
 }
 if(shot){
   if(shot.fire){option(gun,0,true);if(!shot.laser){option(gun,-1,true);option(gun,1,true);}}
   option(gun,-1);option(gun,1);option(gun,0);
 }
 option(bearing,0);
 if(lasers.length||danger||rays.first<=24||stuck>1||!urgent){
    option(bearing,-1);option(bearing+PI,1);
    for(let i=-1;i<=1;i++){
       option(m.angle+.92*i,1);option(m.angle+.92*i,-1);
    }
    if(rays.first<=14){option(m.angle+.91,0);option(m.angle-.91,0);}
 }
 if(stuck>2){option(go+1.25,1);option(go-1.25,1);}
 // 距离临界点前留出一定的转向余地。
 function risk(x,y,k,list,node){
    if(!list)return;
    let worst=0;
    for(let j=0;j<list.length;j+=3){
       const dx=x-list[j],dy=y-list[j+1],dd=dx*dx+dy*dy;
       if(dd>841)continue;
       const d=sqrt(dd),id=list[j+2];
       if(node.used===id)continue;
       let cost=max(0,25-d)*max(0,25-d)*1.45;
       if(d<18.2){
          if(m.shield>k*.05&&node.used==null){node.used=id;cost=adv&&range<95?60:158;}
          else cost+=3100+max(0,820-k*45);
       }
       worst=max(worst,cost);
    }
    node.cost+=worst/(1+.14*k);
 }
 function step(node,a,v,k1,k2){
   let x=node.x,y=node.y,h=node.h;
   for(let k=k1;k<=k2;k++){
     if(v){
       let t=h+clamp(wrap(a-h),-.128,.128);
       let dx=cos(t)*v*5.4,dy=sin(t)*v*5.4;
       let nx=x+dx,ny=y+dy;
       if(blocked(nx,ny)){
          if(blocked(nx,y)){
             nx=dx>0?Math.round((x+T)/S)*S-T:Math.round((x-T)/S)*S+T;
             if(abs(nx-x)>abs(dx)+.01)nx=x;
          }
          if(blocked(nx,ny)){
             ny=dy>0?Math.round((y+T)/S)*S-T:Math.round((y-T)/S)*S+T;
             if(abs(ny-y)>abs(dy)+.01)ny=y;
          }
       }
       if(contact&&dist(nx-contact.x,ny-contact.y)<28.8){nx=x;ny=y;}
       x=nx;y=ny;
     }
     h=wrap(h+clamp(wrap(a-h),-.192,.192));
     if(rays[k])risk(x,y,k,rays[k],node);
     if(node.extra&&node.extra[k])risk(x,y,k,node.extra[k],node);
   }
   node.h=h;node.x=x;node.y=y;
 }
 function motionScore(n){
   let x=n.x,y=n.y,h=n.h,q=n.opt;
   let d=dist(x-foe.x,y-foe.y);
   let c=urgent*(dist(x-plan.wp.x,y-plan.wp.y)-plan.d);
   if(z>3)for(let a of allies)c+=max(0,56-dist(x-a.x,y-a.y))*1.15;
   if(d<desired||range<desired)c+=approach*(max(0,desired-d)-max(0,desired-range));
   let turn=abs(wrap(gun-h));
   if(!urgent)c+=abs(q.v)*.9;
   if(urgent)c+=min(abs(wrap(h-go)),PI-abs(wrap(h-go)))*(loot&&m.weapon!=='laser'?9:2);
   if(range<300||shot)c+=turn*(shot&&shot.laser?67:los&&range<155?12:los?6.5:1.8);
   if(duel&&los&&d<142){
      c+=turn*(seize?18:7);
      if(seize)c+=min(0,d-range)*.78;
   }
   if(pressure&&!adv&&!plan.pin&&(plan.p<.78||back)){
       let side=abs((x-foe.x)*sin(foe.angle)-(y-foe.y)*cos(foe.angle));
       c+=max(0,32-side)*(back?1.95:range<130?1.35:.54);
       if(d<125)c+=abs(cos(bearing-h))*max(0,9-(d-60)*.095);
   }
   if(adv&&d<110)c-=min(0,d-range)*.16;
   if(lasers.length&&z>1.4){
      for(let g of lasers){
        let dx=x-m.x,dy=y-m.y;
        let da=dist(g.f.x-x,g.f.y-y);
        let ready=g.now&&g.gap<.69;
        let show=api.clear(g.f.x,g.f.y,x,y,3);
        let attention=plan.pin&&da>131?.002:clamp(z/12,.12,1);
        let risk=show?(ready?525:185):0;
        if(api.clear(g.p.x,g.p.y,x+dx*.7,y+dy*.7,3))risk+=ready?131:78;
        if(show&&api.clear(g.f.x,g.f.y,x,y,11))risk+=30;
        if(da<650)risk+=(g.dist-da)*1.84;

        let scan=beamCost(g,x,y,.105);
        let future=beamCost(g,x+dx*2.35,y+dy*2.35,.34);
        let later=beamCost(g,x+dx*4,y+dy*4,.5);
        risk=max(risk,scan)+.69*future+.31*later;
        if(g.dist<480&&max(scan,future)>70)risk-=dist(dx,dy)*.85;
        c+=risk*attention;
      }
   }
   if(prev&&prev.move===-q.v&&q.v)c+=1.1;
   if(stuck>1&&dist(x-m.x,y-m.y)<2&&urgent)c+=5+min(16,stuck);
   return c;
 }
 // 算出出膛后的反弹威胁。激光在发射帧内完成，留给精确瞄准。
 function launched(n){
    let o=n.opt,fireFrame=clamp(max(Math.ceil(abs(wrap(o.a-m.angle))/.064),Math.ceil(m.cooldown*60-.001)),1,6);
    let fraction=fireFrame/6,x=m.x+(n.x-m.x)*fraction,y=m.y+(n.y-m.y)*fraction;
    let extra=[];extra.first=99;
    const spread=shot.spread;
    for(let j=spread?-1:0;j<=(spread?1:0);j++){
       const line=api.trace(x,y,o.a+.19*j,175,10);
       if(line.length>1&&line[1].bounce&&line[1].d<(o.v>0?34:23))return false;
       for(let a=2;a<line.length;a++){
          let p=line[a-1],q=line[a],l=q.d-p.d;
          if(p.d>120||l<.0001)break;
          let vx=(q.x-p.x)/l,vy=(q.y-p.y)/l,k=clamp((x-p.x)*vx+(y-p.y)*vy,0,l);
          if(p.d+k<125&&dist(x-p.x-k*vx,y-p.y-k*vy)<(o.v>0?30:24))return false;
       }
       if(allies.length&&friendInPath(line,allies,fireFrame/60))return false;
       addPath(extra,line,m,(fireFrame-1)*140/60,true,-4-j);
    }
    n.extra=extra;
    for(let k=1;k<=2;k++)if(extra[k])risk((m.x+n.x)*.5,(m.y+n.y)*.5,k,extra[k],n);
    return true;
 }
 let nodes=[],horizon=rays.first<=24?min(22,max(14,rays.first+5)):0;
 for(let o of options){
    let n={x:m.x,y:m.y,h:m.angle,cost:0,used:null,extra:null,opt:o};
    step(n,o.a,o.v,1,2);
    n.cost+=motionScore(n);
    if(o.fire){
       if(!shot.laser){
          if(!launched(n))continue;
          if(n.extra.first<=22)horizon=max(horizon,16);
       }
       if(loot&&m.weapon!=='laser'&&shot.d>110)n.cost+=11;
       if(shot.bank)n.cost+=abs(o.v)*4;
       if(duel&&range<85&&!shot.bank)n.cost-=34;
       n.cost-=shot.laser?1250:shot.d<85?62:shot.spread?27:clamp(35-shot.d*.078,10,32);
    }
    nodes.push(n);
 }
 // 以多条候选路线延伸到约一秒后，保留位置和姿态不同的退路。
 function smaller(a,b){return a.cost-b.cost;}
 function diverse(list,num){
    list.sort(smaller);
    let kept=[];
    outer:for(let n of list){
       for(let u of kept)if((n.opt.fire===u.opt.fire)&&abs(n.x-u.x)+abs(n.y-u.y)<9&&abs(wrap(n.h-u.h))<.49)continue outer;
       kept.push(n);if(kept.length>=num)break;
    }
    return kept;
 }
 if(horizon>2){
    for(let k=3;k<=horizon;k+=5){
       let next=[],end=min(k+4,horizon);
       if(k>3)nodes=diverse(nodes,8);
       for(let n of nodes){
          for(let j=0;j<7;j++){
             let v=j===6?0:j<3?1:-1,a=wrap(n.h+(j%3-1)*.95);
             let q={x:n.x,y:n.y,h:n.h,cost:n.cost,used:n.used,extra:n.extra,opt:n.opt};
             step(q,a,v,k,end);
             q.cost+=.25*abs(v);
             if(k===3&&urgent)q.cost+=clamp(urgent*.08,0,.6)*(dist(q.x-plan.wp.x,q.y-plan.wp.y)-plan.d);
             next.push(q);
          }
       }
       nodes=next;
    }
 }
 nodes.sort(smaller);
 const opt=nodes[0].opt;
 return {angle:opt.a,move:opt.v,fire:opt.fire};
}

function decide(s,api){
 if(!V)init(s);
 const m=s.me,foes=s.tanks.filter(f=>f.team!==m.team&&f.alive).sort((a,b)=>D(a,m)-D(b,m));
 if(!foes.length)return {angle:m.angle,move:0,fire:false};
 if(prev&&D(prev,m)<1.8&&abs(prev.move)>.48)stuck++;else stuck=0;
 updateTracks(s,foes);
 const lasers=armed(s,m,foes);if(lasers.length)beamNet(s,api,m,lasers);
 const plan=drivePlan(s,api,m,foes,foes[0],lasers),shot=targetShot(s,api,m,foes),rays=bulletMap(s,api,m);
 const out=moveSearch(s,api,m,foes,plan,shot,rays,lasers);
 if(!Number.isFinite(out.angle)||!Number.isFinite(out.move))return {angle:0,move:0,fire:false};
 if(out.fire)lastFire=s.tick;
 prev={x:m.x,y:m.y,move:out.move};
 return out;
}