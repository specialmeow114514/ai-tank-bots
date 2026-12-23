// Sonnet  ·  弹道擂台 v3  ·  04
// 四车混战优先保命。激光与护盾决定交战距离，敌我身份由 team 确定。
// 每拍先选路与试射，再用同一个运动搜索比较开火和不开火的退路。
// 本文件独立运行，所有持久状态只在当前对局中有效。
const PI=Math.PI,TAU=PI*2,cos=Math.cos,sin=Math.sin,abs=Math.abs,min=Math.min,max=Math.max,sqrt=Math.sqrt;
const wrap=a=>a>PI?a-TAU:a< -PI?a+TAU:a;
const clamp=(x,l,h)=>max(l,min(h,x));
const dist=(x,y)=>sqrt(x*x+y*y);
const D=(a,b)=>dist(a.x-b.x,a.y-b.y);
const aim=(a,b)=>Math.atan2(b.y-a.y,b.x-a.x);
const center={x:640,y:320};
let V,H,prev,stuck=0,loot,finalSpots,tracks=[];
function init(s){
 V=new Uint8Array(256);H=new Uint8Array(256);
 for(const w of s.walls){
   const x=w[0]>>6,y=w[1]>>6,u=w[2]>>6,v=w[3]>>6;
   if(x===u){for(let j=min(y,v);j<max(y,v);j++)V[j*21+x]=1;}
   else {for(let j=min(x,u);j<max(x,u);j++)H[y*21+j]=1;}
 }
 finalSpots=[];
 for(let dx of [0,-17.65,17.65])for(let dy of [0,-17.65,17.65]){
    if(!blocked(640+dx,320+dy))finalSpots.push({x:640+dx,y:320+dy,d:dist(dx,dy)});
 }
}

function blocked(x,y){
 const l=(x-17.599)>>6,r=(x+17.599)>>6,t=(y-17.599)>>6,b=(y+17.599)>>6;
 return (l!==r&&(V[t*21+r]||V[b*21+r]))||(t!==b&&(H[b*21+l]||H[b*21+r]));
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
 let from=max(0,Math.ceil(((m.x+p.x-reach)*.5-6.2)/64)),to=min(20,Math.floor(((m.x+p.x+reach)*.5+6.2)/64));
 for(let i=from;i<=to;i++){
    let x=i*64;
    x+=x<m.x?6.2:-6.2;
    if((x-m.x)*(x-p.x)<=0)continue;
    let vx=2*x-m.x-p.x;
    if(vx*vx+dy*dy>reach*reach)continue;
    let y=m.y+(x-m.x)*dy/vx;
    if(!V[((y+6.2)>>6)*21+i]&&!V[((y-6.2)>>6)*21+i])continue;
    send(Math.atan2(dy,vx),reach);
 }
 from=max(0,Math.ceil(((m.y+p.y-reach)*.5-6.2)/64));to=min(10,Math.floor(((m.y+p.y+reach)*.5+6.2)/64));
 for(let j=from;j<=to;j++){
    let y=j*64;
    y+=y<m.y?6.2:-6.2;
    if((y-m.y)*(y-p.y)<=0)continue;
    let vy=2*y-m.y-p.y;
    if(vy*vy+dx*dx>reach*reach)continue;
    let x=m.x+(y-m.y)*dx/vy;
    if(!H[j*21+((x+6.2)>>6)]&&!H[j*21+((x-6.2)>>6)])continue;
    send(Math.atan2(vy,dx),reach);
 }
}

// 敌方激光没有飞行时间。提前撤出射界，尽量将厚墙留在双方之间。
let hide=null;
function armed(s,m,foes){
 if(m.shield>.36)return [];
 let arr=[];
 for(let f of foes){
   let has=f.weapon==='laser';
   if(!has)for(let it of s.items)if(it.type==='laser'&&D(it,f)<55&&D(it,m)>D(it,f)+8)has=true;
   if(!has||D(m,f)>1170)continue;
   let p=forecast(f,.23);
   arr.push({f,p,dist:D(f,m),gap:abs(wrap(aim(f,m)-f.angle)),now:f.cooldown<.18&&f.ammo>0});
 }
 return arr;
}

function cover(s,api,m,danger,foes){
 const front=danger[0],f=front.f;
 if(hide&&hide.uid===f.id&&s.tick-hide.tick<7&&D(m,hide)>22)return hide;
 const radius=min(530,46*s.remaining-155);
 let best=-1e6,point=null;
 const u=aim(f,m);
 for(let j=-5;j<=5;j++){
    let a=u+j*.52;
    for(let length of [142,338]){
       let p={x:clamp(32+64*Math.floor((m.x+length*cos(a))/64),32,1248),y:clamp(32+64*Math.floor((m.y+length*sin(a))/64),32,608)};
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

// 在激光威胁下用网格 A* 选择有遮挡的进圈或补给路线。短时间沿用同一走廊。
let corridor;
function cellAt(p){return (p.y>>6)*20+(p.x>>6);}
function cellMid(id){return {x:(id%20)*64+32,y:Math.floor(id/20)*64+32};}
function detour(s,api,m,dest,plain,danger){
 let start=cellAt(m),end=cellAt(dest);
 if(start===end||plain.d<75)return plain;
 let f=danger[0].f;
 if(!corridor||s.tick-corridor.tick>8||D(corridor.f,f)>65||corridor.end!==end||corridor.route.indexOf(start)<0){
    const g=new Float64Array(200),est=new Float64Array(200),back=new Int16Array(200),done=new Uint8Array(200);
    let open=[start],checks=0;
    back.fill(-1);g.fill(1e7);g[start]=0;
    function flood(i,k){
       if(k<0||k>=200||done[k])return;
       let w=64;
       if(g[i]+w>=g[k])return;
       const p=cellMid(k);
       const rem=46*s.remaining-D(p,center);
       let factor=clamp((rem-42)/180,0,1);
       if(rem<34)w+=320;
       let df=D(p,f);
       if(df<560&&factor>0){
          w+=factor*(max(0,260-df)*.33);
          if(checks<85&&api.clear(p.x,p.y,f.x,f.y,3))w+=factor*310;
          checks++;
       }
       if(g[i]+w>=g[k])return;
       if(g[k]===1e7)open.push(k);
       g[k]=g[i]+w;back[k]=i;est[k]=g[k]+D(p,dest)*1.04;
    }
    for(let count=0;count<140&&open.length;count++){
       let j=0;
       for(let i=1;i<open.length;i++)if(est[open[i]]<est[open[j]])j=i;
       let c=open[j],a=c%20,b=Math.floor(c/20),k=b*21+a;
       open[j]=open[open.length-1];open.pop();done[c]=1;
       if(c===end)break;
       if(a>0&&!V[k])flood(c,c-1);
       if(a<19&&!V[k+1])flood(c,c+1);
       if(b>0&&!H[k])flood(c,c-20);
       if(b<9&&!H[k+21])flood(c,c+20);
    }
    let route=[];
    if(back[end]!==-1){
       for(let c=end;c>=0&&route.length<200;c=back[c])route.push(c);
       route.reverse();
    }
    corridor={tick:s.tick,route,end,f:{x:f.x,y:f.y}};
 }
 const path=corridor.route,at=path.indexOf(start);
 if(at<0||at===path.length-1)return plain;
 let p=cellMid(path[at]);
 for(let i=at+1;i<min(path.length,at+5);i++){
    let a=cellMid(path[i]);
    if(!api.clear(m.x,m.y,a.x,a.y,14.39))break;
    if(i>at+1&&api.clear(a.x,a.y,f.x,f.y,3))break;
    p=a;
 }
 return {p,d:plain.d};
}

// 先到中央四格之一，再贴着能站立的最近边界。锁住下一个可达路标，防止格线两侧反复改道。
let home,anchor,settle=-1;
function enterZone(s,api,m,danger){
 const dm=D(m,center),slack=s.remaining*46-dm;
 const far=dm>72;
 let winner=null,best=1e9;
 const nearGoals=far?[{x:608,y:288},{x:608,y:352},{x:672,y:288},{x:672,y:352}]:finalSpots;
 for(let t of nearGoals){
    let r=route(api,m,t);
    let score=r.d+(far?0:t.d*4);
    if(home&&D(t,home)<1)score-=far?88:5;
    if(far&&danger.length&&api.clear(danger[0].f.x,danger[0].f.y,t.x,t.y,3))score+=max(0,min(125,slack-80));
    if(score<best){winner={r,t};best=score;}
 }
 if(!winner)return route(api,m,center);
 let t=winner.t,r=winner.r;
 if(far&&home&&D(t,home)<1&&anchor&&s.tick<settle&&D(m,anchor)>9&&api.clear(m.x,m.y,anchor.x,anchor.y,14.39))return {p:anchor,d:r.d};
 if(far&&danger.length)r=detour(s,api,m,t,r,danger);
 home=t;anchor=r.p;settle=s.tick+16;
 return r;
}

// 圈边告急时改用固定的单调最短路，避免敌车移动引起折返。
let towards;
function exitPoint(api,m){
 if(!towards){
    towards=new Int16Array(200);towards.fill(-1);
    const q=[89,90,109,110];
    for(let c of q)towards[c]=c;
    for(let j=0;j<q.length;j++){
       let c=q[j],x=c%20,y=Math.floor(c/20),k=c+y;
       if(x>0&&!V[k]&&towards[c-1]<0){towards[c-1]=c;q.push(c-1);}
       if(x<19&&!V[k+1]&&towards[c+1]<0){towards[c+1]=c;q.push(c+1);}
       if(y>0&&!H[k]&&towards[c-20]<0){towards[c-20]=c;q.push(c-20);}
       if(y<9&&!H[k+21]&&towards[c+20]<0){towards[c+20]=c;q.push(c+20);}
    }
 }
 let c=cellAt(m),p=cellMid(c);
 for(let i=0;i<6&&towards[c]>=0&&c!==towards[c];i++){
    c=towards[c];
    let w=cellMid(c);
    if(api.clear(m.x,m.y,w.x,w.y,14.37))p=w;
    else if(i===0&&D(m,p)<5)p=w;
 }
 return p;
}

function drivePlan(s,api,m,foes,foe,danger){
 const dm=D(m,center), duel=foes.length===1,close=D(m,foe);
 if(dm>70&&s.remaining<13&&s.remaining*46-dm<235){
    let wp=exitPoint(api,m);
    return {wp,urgency:6,a:aim(m,wp),d:D(m,wp),rescue:true};
 }
 let score=0,dest=null,way=null,urgency=0;
 if(s.time<33){
    for(let it of s.items){
       let val=it.type==='laser'?(m.weapon==='laser'?0:905):it.type==='shield'?(m.shield>4?330:835):
              m.weapon==='normal'&&m.ammo>=3?380:0;
       if(!val)continue;
       if(s.tanks.some(a=>a.alive&&a.team===m.team&&a.id!==m.id&&D(a,it)+15<D(m,it)))continue;
       if(danger.length){
          if(it.type==='spread')continue;
          for(let g of danger){
             if(D(g.f,it)<D(g.f,m)-70)val-=350;
             if(api.clear(g.f.x,g.f.y,it.x,it.y,3))val-=345;
          }
       }
       if(loot&&D(loot,it)<1)val+=62;
       if(val-D(m,it)<score||D(it,center)*1.1+D(m,it)*.61>46*s.remaining-205)continue;
       const r=route(api,m,it);
       val-=r.d;
       if(s.time>23)val-=max(0,D(it,center)-230)*(s.time-23)*.12;
       if(val<score)continue;
       for(let f of foes){
          if(D(f,it)>r.d+85)continue;
          let dif=route(api,f,it).d-r.d;
          if(dif< -28)val-=900;
          else if(dif<85)val-=max(0,(65-dif)*3);
       }
       if(val>score){score=val;dest=it;way=r;}
    }
 }
 loot=dest;
 if(dest)urgency=1.25;
 else if(danger.length&&s.time<28&&dm+385<s.remaining*46){
    dest=cover(s,api,m,danger,foes);way=route(api,m,dest);urgency=1.48;
 }
 else if(s.time>=27.5||dm>46*s.remaining-350){
    way=enterZone(s,api,m,danger);
    urgency=1.14+clamp((dm+286-s.remaining*46)*.02,0,6)+clamp((5-s.remaining)*1.4,0,6);
 }else if(m.shield>1.2||m.weapon==='laser'||(duel&&close>295)){
    dest=foe;way=route(api,m,foe);urgency=m.shield>1.2?1.45:.87;
 }else if(dm>385){
    dest=center;way=route(api,m,center);urgency=.75;
 }
 let wp=way?way.p:m;
 if(D(m,wp)<3)urgency=0;
 return {wp,urgency,a:aim(m,wp),d:D(m,wp)};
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
    tracks[e.id]={x:e.x,y:e.y,vx:old?vx*.63+old.vx*.37:vx,vy:old?vy*.63+old.vy*.37:vy};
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

let lock;
function targetShot(s,api,m,foes){
 const laser=m.weapon==='laser',spread=m.weapon==='spread';
 if(m.ammo<(spread?3:1)||m.cooldown>(laser ? .31:.24))return null;
 const limit=laser?1152:spread?280:340;
 const enemies=foes.filter(f=>D(m,f)<limit+28);
 if(!enemies.length)return null;
 let best=null,high=-1e5;
 let team=s.tanks.filter(f=>f.alive&&f.id!==m.id&&f.team===m.team);
 const targets=[];
 for(let f of enemies){
    let d=D(f,m),u=tracks[f.id];
    const lag=min(.1,max(m.cooldown,abs(wrap(aim(m,f)-m.angle))*.23));
    let lead=laser ? .056:min(.67,d/158+lag*.64);
    let fast=dist(u.vx,u.vy);
    let p=forecast(f,lead);
    let alt=laser?p:forecast(f,min(.85,lead+.28));
    targets.push({f,d,fast,p,alt});
 }
 function probe(a,far){
    a=wrap(a);
    let turn=abs(wrap(a-m.angle)),ready=turn<.3837&&m.cooldown<.0999;
    let ray=api.trace(m.x,m.y,a,far,laser?3:5);
    for(let j=1;j<ray.length;j++){
       const l=ray[j-1],r=ray[j],len=r.d-l.d;
       if(len<.001)continue;
       const dx=(r.x-l.x)/len,dy=(r.y-l.y)/len;
       if(j>1){
          const k=clamp((m.x-l.x)*dx+(m.y-l.y)*dy,0,len);
          if((laser||l.d+k<84)&&dist(l.x+dx*k-m.x,l.y+dy*k-m.y)<19)return;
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
          if(!laser){
             const at=clamp((t.f.x-l.x)*dx+(t.f.y-l.y)*dy,0,len);
             const offset=dist(l.x+dx*at-t.f.x,l.y+dy*at-t.f.y);
             err=min(miss,offset+min(12,t.fast*.14));
          }
          if(err>(laser?14.5:spread?22:16.6))continue;
          let value=130-(laser?d*.046:d*.227)-(j-1)*(laser?4:11)-err*(laser ? .9:1.25)
                   -turn*(laser?17:14)-(t.f.shield>.05?(laser?53:17):0)+(ready?(laser?55:13):0);
          if(!laser&&d>225&&t.fast>64)value-=9;
          if(value>high){
             high=value;
             best={a,fire:ready,laser,spread,f:t.f,d,bank:j-1,miss:err};
          }
       }
    }
 }
 if(lock&&lock.laser===laser&&lock.spread===spread)probe(lock.a,limit);
 for(let t of targets){
    let a=aim(m,t.p);
    probe(a,limit);
    let diff=wrap(a-m.angle);
    if(abs(diff)>.38&&abs(diff)<.38+14/max(24,t.d))probe(m.angle+Math.sign(diff)*.381,limit);
    if(!laser&&D(t.p,t.f)>9)probe(aim(m,t.f),limit);
 }
 if(!(best&&best.fire&&(!best.bank||laser))&&(laser||D(m,foes[0])<272)){
    // 交错采样反射角，对已找到的线路逐拍重验。
    if(laser)mirrors(m,targets[0].p,min(760,targets[0].d+390),probe);
    let turns=laser?39:24;
    let start=s.tick*.381966;
    start=(start-Math.floor(start))*(TAU/turns);
    for(let i=0;i<turns;i++){
       let a=wrap(m.angle+start+(i/turns-.5)*TAU);
       probe(a,laser?1152:285);
       if(laser&&best&&best.fire&&best.miss<7&&best.f.shield<.01)break;
    }
    if(laser&&!(best&&best.fire))for(let i=-9;i<=9;i++)probe(m.angle+i*.042,1152,false);
 }
 if(best&&best.bank){
    let a=best.a;
    let adjust=min(.075,max(.007,best.miss/max(25,best.d)));
    probe(a+adjust,limit);probe(a-adjust,limit);
 }
 if(best&&!laser&&high<18)return null;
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
 const foe=foes[0],range=D(m,foe),bearing=aim(m,foe),z=s.remaining,md=D(m,center);
 const danger=range<245,enemyAngle=wrap(foe.angle-bearing-PI);
 const los=range<330&&api.clear(m.x,m.y,foe.x,foe.y,3);
 const safe=m.shield>.45,adv=safe&&foe.shield<.3,threat=foe.weapon==='laser';
 const enemyReady=foe.ammo>=(foe.weapon==='spread'?3:1)&&foe.cooldown<.24;
 const gun=shot?shot.a:bearing;
 const desired=adv?36:threat?270:foe.shield>.3?240:foes.length>1?222:167;
 let urgent=plan.urgency;
 let pressure=enemyReady&&abs(enemyAngle)<.83&&los;
 let approach=(los?1:.4)*(pressure?1.94:.94)*(adv ? .15:1);
 if(adv&&plan.d>30)approach=0;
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
    if(plan.rescue){option(go,0);option(go+PI,0);}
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
             nx=dx>0?Math.round((x+17.6)/64)*64-17.6:Math.round((x-17.6)/64)*64+17.6;
             if(abs(nx-x)>abs(dx)+.01)nx=x;
          }
          if(blocked(nx,ny)){
             ny=dy>0?Math.round((y+17.6)/64)*64-17.6:Math.round((y-17.6)/64)*64+17.6;
             if(abs(ny-y)>abs(dy)+.01)ny=y;
          }
       }
       if(contact&&dist(nx-contact.x,ny-contact.y)<28.8){nx=x;ny=y;}
       x=nx;y=ny;
     }
     h=wrap(h+clamp(wrap(a-h),-.192,.192));
     if(z<16){
        let slack=(z-k*.05)*46-dist(x-640,y-320);
        if(slack<1)node.cost+=(slack<0?5200+max(0,2000-k*130):60)/(1+k*.17);
        else if(slack<20)node.cost+=(20-slack)*.7;
     }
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
   if(urgent)c+=min(abs(wrap(h-go)),PI-abs(wrap(h-go)))*2;
   if(range<300||shot)c+=turn*(shot&&shot.laser?42:los&&range<155?12:los?6.5:1.8);
   if(pressure&&!adv){
       let side=abs((x-foe.x)*sin(foe.angle)-(y-foe.y)*cos(foe.angle));
       c+=max(0,32-side)*(range<130?1.35:.54);
       if(d<125)c+=abs(cos(bearing-h))*max(0,9-(d-60)*.095);
   }
   if(adv&&d<110)c-=min(0,d-range)*.16;
   if(lasers.length&&z>1.4){
      for(let g of lasers){
        let dx=x-m.x,dy=y-m.y;
        let da=dist(g.f.x-x,g.f.y-y);
        let ready=g.now&&g.gap<.69;
        let show=api.clear(g.f.x,g.f.y,x,y,3);
        let zone=clamp((z*46-md-165)/155,0,1);
        let risk=show?(ready?168:84):0;
        if(api.clear(g.p.x,g.p.y,x+dx*.7,y+dy*.7,3))risk+=ready?60:41;
        if(show&&api.clear(g.f.x,g.f.y,x,y,11))risk+=30;
        if(da<475)risk+=(g.dist-da)*1.03;

        c+=risk*zone;
      }
   }
   if(plan.rescue){
      const f=abs(wrap(go-m.angle))<PI*.5?1:-1;
      const target=f>0?go:wrap(go+PI);
      let aligned=abs(wrap(target-m.angle))<.83;
      c+=abs(wrap(q.a-target))*47+abs(q.v-(aligned?f:0))*41;
   }
   if(urgent&&z<13&&plan.d>6){
      const da=abs(wrap(h-go));
      c+=min(da,PI-da)*min(24,3*urgent);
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
       if(line.length>1&&line[1].bounce&&line[1].d<18)return false;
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
       if(shot.bank)n.cost+=abs(o.v)*4;
       n.cost-=shot.laser?420:shot.d<85?62:shot.spread?27:clamp(35-shot.d*.078,10,32);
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
 if(horizon){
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
 const lasers=armed(s,m,foes);
 const plan=drivePlan(s,api,m,foes,foes[0],lasers),shot=targetShot(s,api,m,foes),rays=bulletMap(s,api,m);
 const out=moveSearch(s,api,m,foes,plan,shot,rays,lasers);
 if(!Number.isFinite(out.angle)||!Number.isFinite(out.move))return {angle:0,move:0,fire:false};
 prev={x:m.x,y:m.y,move:out.move};
 return out;
}