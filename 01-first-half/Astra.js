// Astra | 弹道擂台 v3 | 01
// 坐标均为场地像素，角度为弧度，预测时间以秒计。
const PI=Math.PI, TAU=2*PI, sin=Math.sin, cos=Math.cos, atan=Math.atan2,
  min=Math.min, max=Math.max, abs=Math.abs, sqrt=Math.sqrt;
function clamp(x,a,b) {return x<a?a:x>b?b:x}
function wrap(a) {if (a>3*PI || a< -3*PI)a%=TAU;if (a>PI)a-=TAU;if (a< -PI)a+=TAU;return a}
function sq(x) {return x*x}
function len(x,y) {return sqrt(x*x+y*y)}
function dist(a,b) {return sqrt(sq(a.x-b.x)+sq(a.y-b.y))}
function aim(a,b) {return atan(b.y-a.y,b.x-a.x)}
const center={x:640,y:320};
let nodes=[], barriers=[], lastGoal=null, memo=[], stuck=0, previous=null;
function cell(x,y) {return clamp(x>>6,0,19)+20*clamp(y>>6,0,9)}
function index(p) {return cell(p.x,p.y)}
function init(s) {
  // 单元格的四向通路和附近的碰撞盒。
  let R=[],D=[];
  for (let i=0;i<200;i++)nodes.push({x:32+64*(i%20),y:32+64*((i/20)|0),id:i,adj:[],walls:[]});
  for (let l of s.walls) {
    let x1=min(l[0],l[2]),y1=min(l[1],l[3]),x2=max(l[0],l[2]),y2=max(l[1],l[3]);
    if (x1===x2) {
      if (x1>0)for (let y=y1;y<y2;y+=64)R[cell(x1-1,y)]=true;
    }else{
      if (y1>0)for (let x=x1;x<x2;x+=64)D[cell(x,y1-1)]=true;
    }
    let w={x1:x1-17.6,y1:y1-17.6,x2:x2+17.6,y2:y2+17.6};
    barriers.push(w);
    for (let y=max(0,(y1>>6)-1);y<=min(9,y2>>6);y++)
      for (let x=max(0,(x1>>6)-1);x<=min(19,x2>>6);x++)nodes[20*y+x].walls.push(w);
  }
  for (let i=0;i<200;i++) {
    if (i%20<19 && !R[i]) {nodes[i].adj.push(i+1);nodes[i+1].adj.push(i)}
    if (i<180 && !D[i]) {nodes[i].adj.push(i+20);nodes[i+20].adj.push(i)}
  }
}

// 按需缓存绕墙到各格的最短步数。
function steps(id) {
  if (memo[id])return memo[id];
  let d=new Int16Array(200),q=[id];d.fill(999);d[id]=0;
  for (let i=0;i<q.length;i++) {
    let v=q[i],a=nodes[v].adj;
    for (let j=0;j<a.length;j++) {
      let u=a[j];
      if (d[u]===999) {q.push(u);d[u]=d[v]+1}
    }
  }
  return memo[id]=d;
}
function travel(p,g) {
  let d=dist(p,g);
  return max(d,.76*64*steps(index(p))[index(g)]+.18*d-18);
}
function clear(api,m,t,r=14.3) {return api.clear(m.x,m.y,t.x,t.y,r)}

// 取最短路径中能直达的最远路标，转角处优先沿墙滑动。
function waypoint(api,m,g) {
  if (clear(api,m,g))return g;
  let a=index(m),b=index(g),d=steps(b),w=nodes[a];
  for (let i=0;i<9 && a!==b;i++) {
    let cost=Infinity,u=a;
    for (let j of nodes[a].adj)if (d[j]<d[a]) {
      let v=dist(nodes[j],g)+.55*dist(nodes[j],m);
      if (v<cost) {u=j;cost=v}
    }
    if (u===a)break;
    a=u;
    if (clear(api,m,nodes[a]))w=nodes[a];
    else if (i>=2)break;
  }
  if (dist(m,w)<4) {
    let p=api.path(m.x,m.y,g.x,g.y);
    for (let t of p)if (dist(m,t)>6)return t;
    return g;
  }
  return w;
}
// 最终目标可能在墙内。对四个接近方向分别找可停靠的最近点。
let pads=null,pad=null;
function nearestCenter(m) {
  if (!pads) {
    pads=[];
    for (let j of [89,90,109,110]) {
      let n=nodes[j],sx=n.x<640?-1:1,sy=n.y<320?-1:1;
      let best=Infinity,g=null;
      for (let ox of [.025,17.615])for (let oy of [.025,17.615]) {
        let x=640+sx*ox,y=320+sy*oy;
        let d=len(ox,oy);
        if (d>=best)continue;
        if (n.walls.some(w=>x>w.x1 && x<w.x2 && y>w.y1 && y<w.y2))continue;
        best=d;g={x,y,offset:d};
      }
      if (g)pads.push(g);
    }
  }
  let score=Infinity,g=center;
  for (let t of pads) {
    let d=travel(m,t),v=d+t.offset*5;
    if (pad===t)v-=22;
    if (v<score) {g=t;score=v}
  }
  return pad=g;
}

// 先争能赢的补给。没有优势时留在有退路的掩体处。
let shelter=null,relocate=-10;
function hide(s,api,m,foes,mid) {
  if (shelter && s.tick-relocate<7)return shelter;
  let best=-Infinity,g=mid;
  let home=steps(index(m)),back=steps(index(mid)),rad=min(530,(s.remaining-5)*30-225);
  let urgent=foes.some(t=>t.weapon==='laser'&&dist(m,t)<510);
  for (let j=0;j<200;j++) {
    let n=nodes[j],r=dist(n,center);
    if (r>rad || home[j]>9 || back[j]*64>s.remaining*78-290)continue;
    let travelCost=home[j]*15+dist(m,n)*.20;
    let secure=700,crowd=0;
    for (let t of foes) {
      let d=dist(t,n);
      if (t.weapon==='laser')d-=280;
      secure=min(secure,d);
      crowd+=max(0,300-d);
    }
    let score=min(540,secure)*.69-crowd*.3-travelCost-(r*.076)-12*abs(n.adj.length-2);
    if (urgent)score+=min(600,secure)*.36;
    if (n===shelter)score+=28;
    if (score>best) {best=score;g=n}
  }
  relocate=s.tick;
  return shelter=g;
}
function chooseGoal(s,api,m,foes) {
  let mid=nearestCenter(m);
  if (s.remaining<7.8 || s.remaining*46<dist(m,center)+265 || s.remaining*68<travel(m,mid)+372)return mid;
  let armed=m.weapon==='laser',guard=m.shield>1.5;
  let best=0,g=null;
  for (let a of s.items) {
    if (a.type==='spread'||a.type==='laser'&&armed)continue;
    let d=travel(m,a);
    if (allies.some(t=>travel(t,a)+45<d))continue;
    if (d+travel(a,mid)>(s.remaining-3.6)*76)continue;
    let value=a.type==='laser'?975:770;
    if (a.type==='shield'&&m.shield>d/96+1.8)value-=520;
    let nearer=Infinity;
    for (let t of foes)nearer=min(nearer,travel(t,a)-(t.weapon==='laser'&&!guard?160:0));
    let score=value-d-clamp((d+18-nearer)*3.15,0,875);
    if (!guard && !armed)score-=max(0,224-nearer)*.65;
    if (!guard && foes.some(t=>t.weapon==='laser'&&dist(t,a)<440 && d>120))score-=440;
    if (lastGoal && dist(a,lastGoal)<1)score+=72;
    if (d<85)score+=120;
    if (score>best) {best=score;g=a}
  }
  if (g && (!armed || !guard && best>385))return g;
  if ((armed || m.shield>3) && foes.length) {
    let target=foes[0],mnd=Infinity;
    for (let t of foes) {
      let d=travel(m,t)+(t.shield>1.5?170:0);
      if (!guard && t.weapon==='laser')d+=160;
      if (d<mnd) {mnd=d;target=t}
    }
    if (guard || target.weapon!=='laser'&&armed)return target;
  }
  return hide(s,api,m,foes,mid);
}

// 以半个决策周期取样。只保留在最大可能移动范围内、已经可命中我的弹。
function threats(s,api,m) {
  let arr=[];
  for (let b of s.bullets) {
    let dmax=min(crowded ? 0.8:1.1,b.life);
    if (sq(b.x-m.x)+sq(b.y-m.y)>sq(dmax*248+37))continue;
    if (!(dmax>0))continue;
    let p=api.trace(b.x,b.y,atan(b.vy,b.vx),140*dmax,max(0,10-b.bounces));
    let i=1;
    for (let k=1;k<=22;k++) {
      let d=7*k;
      while (i<p.length && p[i].d<d-.001)i++;
      if (i>=p.length)break;
      if (b.owner===m.id && !b.bounces && i===1)continue;
      let a=p[i-1],e=p[i],f=(d-a.d)/max(.001,e.d-a.d);
      let x=a.x+(e.x-a.x)*f,y=a.y+(e.y-a.y)*f;
      if (sq(x-m.x)+sq(y-m.y)>sq(5.4*k+39))continue;
      if (!arr[k])arr[k]=[];
      arr[k].push(x,y);
    }
  }
  return arr;
}
function bulletCost(x,y,h,k,guard) {
  let risk=0;
  for (let j=0;j<h.length;j+=2) {
    let dd=sq(x-h[j])+sq(y-h[j+1]);
    if (dd>1444)continue;
    let d=sqrt(dd);
    let q=d<18.7?2150+16*(19-d):d<22?172+32*(22-d):.64*sq(38-d);
    risk=max(risk,q);
  }
  return risk*(1.15-k*.042)*(guard>k*.05+.04 ? 0.06:1);
}

// 把目标依次关于可反射的墙面作镜像，求一次反射的候选角。
// 最终仍由裁判的 trace 核验遮挡、墙角和后续反射。
let planes=null;
function mirrors(from,to,margin) {
  if (!planes) {
    planes=[];
    for (let i=0;i<=31;i++)planes.push([]);
    for (let l of barriers) {
      let x1=l.x1+17.6,x2=l.x2-17.6,y1=l.y1+17.6,y2=l.y2-17.6;
      if (abs(x1-x2)<1) {
        planes[Math.round(x1/64)].push(y1-6.19,y2+6.19);
        planes[21+Math.round(y1/64)].push(x1-6.19,x1+6.19);
        planes[21+Math.round(y2/64)].push(x2-6.19,x2+6.19);
      }else{
        planes[21+Math.round(y1/64)].push(x1-6.19,x2+6.19);
        planes[Math.round(x1/64)].push(y1-6.19,y1+6.19);
        planes[Math.round(x2/64)].push(y2-6.19,y2+6.19);
      }
    }
  }
  let angles=[];
  for (let i=0;i<32;i++) {
    let vert=i<21,edge=(vert?i:i-21)*64;
    let a=vert?from.x:from.y,b=vert?to.x:to.y;
    let c=vert?from.y:from.x,d=vert?to.y:to.x;
    let sign=a<edge?-1:1;
    edge+=sign*6.2;
    let near=sign*(a-edge),far=sign*(b-edge);
    if (near<.1 || far< -margin)continue;
    let size=near+max(far,1);
    if (sq(size)+sq(d-c)>sq(1154+margin))continue;
    let f=near/size,at=c+(d-c)*f;
    let spans=planes[i],best=f*margin+1,pos=0,found=false;
    for (let j=0;j<spans.length;j+=2) {
      let p=clamp(at,spans[j],spans[j+1]),e=abs(at-p);
      if (e<best) {pos=p;best=e;found=true;if (e===0)break}
    }
    if (found)angles.push(vert?atan(pos-c,edge-a):atan(edge-a,pos-c));
  }
  return angles;
}

// 激光在发射帧就结算，原地转炮。按射线先后判断拦截，留出目标移动余量。
function laserShot(s,api,m,foes) {
  let best=null,score=-1;
  let delay=clamp(Math.ceil(60*m.cooldown-.00001),1,6);
  function ray(a,now) {
    a=Math.round(wrap(a)*10000)*.0001;
    let turn=abs(wrap(a-m.angle)),dt=max(delay,Math.ceil(turn/.064))/60;
    if (now && turn>.38385)return;
    now=turn<=.38385;
    let path=api.trace(m.x,m.y,a,1152,3);
    for (let i=1;i<path.length;i++) {
      let u=path[i-1],v=path[i],dx=v.x-u.x,dy=v.y-u.y;
      let inv=1/max(.0001,dx*dx+dy*dy),f=2,hit=null,miss=0;
      for (let t of s.tanks) {
        if (!t.alive || t.id===m.id && i===1)continue;
        let friend=t.team===m.team;
        let x=t.x-u.x,y=t.y-u.y;
        let r=clamp((x*dx+y*dy)*inv,0,1);
        let d=sq(x-r*dx)+sq(y-r*dy);
        if (friend && d<sq(t.id===m.id?19:28) && r<f) {f=r;hit=t;continue}
        if (friend)continue;
        let tx=x+t.vx*min(dt*.60,.10),ty=y+t.vy*min(dt*.60,.10);
        let h=clamp((tx*dx+ty*dy)*inv,0,1);
        let e=sq(tx-h*dx)+sq(ty-h*dy);
        if (e<sq(now?15.2:21) && h<f) {hit=t;f=h;miss=sqrt(e)+sqrt(d)*.55}
      }
      if (hit) {
        if (hit.team===m.team)break;
        // 即使目标突然变向，也避免激光沿原路返回。
        if (now && (miss>7.5 || allies.length)) {
          let unsafe=false;
          for (let j=i+1;j<path.length;j++) {
            if (segmentDistance(m,path[j-1],path[j])<19) {unsafe=true;break}
            for (let ally of allies) {
              if (segmentDistance(ally,path[j-1],path[j])<29) {unsafe=true;break}
            }
          }
          if (unsafe)break;
        }
        let q=(hit.shield>dt?75:185)+(hit.weapon==='laser'?25:0)-miss-turn*12-i*.8;
        if (now)q+=hit.shield>dt && dt<.095 && hit.shield<.19?34:200;
        if (q>score) {
          score=q;best={angle:a,d:dist(m,hit),laser:true,now,shield:hit.shield>dt,miss};
        }
        break;
      }
    }
  }
  for (let t of foes) {
    let d=dist(m,t);
    if (d>1170)continue;
    let a=aim(m,t),dt=clamp(abs(wrap(a-m.angle))/3.84,.017,.1);
    let b=atan(t.y-m.y+t.vy*dt*.7,t.x-m.x+t.vx*dt*.7);
    ray(b,abs(wrap(b-m.angle))<=.38385);
    ray(a,abs(wrap(a-m.angle))<=.38385);
  }
  if (score>375)return best;
  for (let i=-17;i<=17;i++)ray(m.angle+i*.0225,true);
  if (best && best.now && !best.shield && best.miss<12)return best;
  let probes=0;
  for (let t of foes) {
    if (dist(m,t)>1165)continue;
    for (let b of mirrors(m,t,14)) {
      if (++probes>24)break;
      ray(b,false);
    }
    if (probes>24)break;
  }
  if (best && best.now)return best;
  if (crowded)return best;
  let phase=(s.tick%5)*.013;
  for (let i=0;i<20;i++) {
    let t=.394+i*.091+phase;
    ray(m.angle+(i%2?t:-t),false);
  }
  return best;
}

// 滑行预测与短程拦截。弹量足够时尝试借一面墙绕过掩体。
function project(t,dt) {
  let p={x:t.x,y:t.y};
  while (dt>.0001) {
    let delta=min(dt,.10);
    glide(p,t.vx*delta,t.vy*delta); dt-=delta;
  }
  return p;
}
function segmentDistance(p,u,v) {
  let dx=v.x-u.x,dy=v.y-u.y;
  let f=clamp(((p.x-u.x)*dx+(p.y-u.y)*dy)/max(.001,dx*dx+dy*dy),0,1);
  return len(p.x-u.x-f*dx,p.y-u.y-f*dy);
}
function safeShot(s,api,m,a,spread) {
  for (let side=spread?-1:0;side<=(spread?1:0);side++) {
    let path=api.trace(m.x,m.y,a+side*.19,245,4);
    for (let i=1;i<path.length;i++) {
      let u=path[i-1],v=path[i];
      if (i>1 && u.d<58 && segmentDistance(m,u,v)<25)return false;
      for (let t of allies)if (segmentDistance(t,u,v)<32)return false;
    }
  }
  return true;
}
function shot(s,api,m,foes) {
  let spread=m.weapon==='spread';
  if (m.weapon==='laser') {
    if (m.cooldown>.1 || !m.ammo)return null;
    return laserShot(s,api,m,foes);
  }
  if (m.cooldown>.30 || m.ammo<(spread?3:1))return null;
  let best=null,value=-Infinity,probe=0;
  for (let t of foes) {
    let d=dist(m,t);
    if (d>365)continue;
    if (d>100 && s.items.some(i=>i.type==='laser'&&dist(m,i)<68))continue;
    if (d>174 && m.ammo<=1)continue;
    let dx=t.x-m.x,dy=t.y-m.y;
    let approaching=(dx*t.vx+dy*t.vy)/max(1,d);
    let dt=clamp((d-12)/max(70,140-approaching),.05,.54);
    let p=project(t,dt);
    if (!clear(api,m,p,3.2) && clear(api,m,t,3.2))p=t;
    let direct=clear(api,m,p,3.05);
    function offer(a,range,bank) {
      let diff=abs(wrap(a-m.angle));
      let now=diff<.3838 && m.cooldown<=.10001;
      let q=300-range*.58-diff*53-(bank?36:0)+(now?32:0)+(t.weapon==='laser'?27:0);
      if (q>value) {
        value=q;best={angle:a,d:range,laser:false,now,bank};
      }
    }
    if (direct)offer(aim(m,p),d,false);
    if (crowded || d>270 || direct && best && best.now || m.cooldown>.10 || m.ammo<2 || probe>=10)continue;
    for (let a of mirrors(m,p,5)) {
      let diff=abs(wrap(a-m.angle));
      if (diff>1.25)continue;
      if (++probe>10)break;
      let path=api.trace(m.x,m.y,a,376,2);
      if (path.length<3)continue;
      let u=path[1],v=path[2];
      if (u.d<44 || segmentDistance(p,u,v)>13)continue;
      offer(a,u.d+dist(u,p),true);
    }
  }
  if (best && best.now && !safeShot(s,api,m,best.angle,spread))return null;
  return best;
}

// 看敌方炮口、装填及视线。对即将暴露的位置也计入代价。
function exposure(s,api,m,foes,p,time) {
  if (m.shield>time+.12)return 0;
  let cost=0;
  for (let t of foes) {
    let laser=t.weapon==='laser'&&t.ammo>0;
    let dx=p.x-t.x,dy=p.y-t.y,d=len(dx,dy);
    if (d>(laser?800:236))continue;
    let rel=abs(wrap(atan(dy,dx)-t.angle));
    let ready=max(t.cooldown,rel/3.84)-time;
    let fire=ready<.105?1:ready<.30 ? 0.69:.32;
    let radius=laser?455:t.weapon==='spread'?205:165;
    let near=max(0,radius-d);
    cost+=near*(laser ? 0.14:.07);
    if (!laser && !near)continue;
    if (!api.clear(t.x,t.y,p.x,p.y,3)) {
      if (laser && time>.22 && ready<.2 && api.clear(t.x+.15*t.vx,t.y+.15*t.vy,p.x,p.y,3))cost+=fire*154;
      continue;
    }
    if (laser) {
      cost+=fire*(370+near*.35);
    }else{
      cost+=fire*(.60*near+max(0,104-d)*1.4);
    }
  }
  return cost;
}

// 预投射对方当前可射的扇区，保留穿过我方下一步活动范围的反弹线段。
let beams=[];
function sensors(s,api,m,foes) {
  beams=[];
  if (m.shield>.6)return;
  let probes=0;
  for (let t of foes) {
    if (t.weapon!=='laser'||t.ammo<1 || t.cooldown>.3 || dist(m,t)>850)continue;
    let nx=0;
    for (let j=0;j<(crowded?15:31);j++) {
      if (++probes>58)return;
      let off=j===0?0:(j%2?1:-1)*((j+1)>>1)*.036;
      let a=t.angle+off;
      let p=api.trace(t.x,t.y,a,1152,3);
      for (let i=2;i<p.length;i++) {
        let u=p[i-1],v=p[i];
        if (max(u.x,v.x)<m.x-70 || min(u.x,v.x)>m.x+70 || max(u.y,v.y)<m.y-70 || min(u.y,v.y)>m.y+70)continue;
        let dx=v.x-u.x,dy=v.y-u.y;
        let inv=1/max(1e-6,dx*dx+dy*dy),f=clamp(((m.x-u.x)*dx+(m.y-u.y)*dy)*inv,0,1);
        if (sq(m.x-u.x-f*dx)+sq(m.y-u.y-f*dy)>4900)continue;
        beams.push({x:u.x,y:u.y,dx,dy,inv,c:abs(off)>.39 ? 0.40:1});
        if (++nx>=18)break;
      }
      if (nx>=18 || beams.length>=35)break;
    }
    if (beams.length>=35)break;
  }
}
function laserDanger(p) {
  let danger=0;
  for (let b of beams) {
    let x=p.x-b.x,y=p.y-b.y,f=clamp((x*b.dx+y*b.dy)*b.inv,0,1);
    let d=sq(x-b.dx*f)+sq(y-b.dy*f);
    if (d<1521)danger=max(danger,b.c*(d<400?315-d*.26:(39-sqrt(d))*7));
  }
  return danger;
}

// 短程运动学，横纵轴依次尝试后沿墙滑动。
function glide(p,dx,dy) {
  let x=p.x,y=p.y,nx=x+dx,ny=y+dy;
  let a=nodes[cell(nx,y)].walls;
  for (let i=0;i<a.length;i++) {
    let l=a[i];
    if (nx>l.x1 && nx<l.x2 && y>l.y1+.0001 && y<l.y2-.0001) {
      nx=x<=l.x1+.001?l.x1:x>=l.x2-.001?l.x2:x;
    }
  }
  a=nodes[cell(nx,ny)].walls;
  for (let i=0;i<a.length;i++) {
    let l=a[i];
    if (nx>l.x1+.0001 && nx<l.x2-.0001 && ny>l.y1 && ny<l.y2) {
      ny=y<=l.y1+.001?l.y1:y>=l.y2-.001?l.y2:y;
    }
  }
  p.x=nx;p.y=ny;
}
// 密集火力下优先计算已经在场的子弹，限制可选的探测角与远期采样。
let crowded=false,allies=[];

// 控制器每 0.1 秒重新规划，只执行所选轨迹的第一步。
function decide(s, api) {
  crowded=s.bullets.length>=11;
  if (!nodes.length)init(s);
  let m=s.me,foes=s.tanks.filter(t=>t.alive && t.team!==m.team).sort((a,b)=>dist(a,m)-dist(b,m));
  allies=s.tanks.filter(t=>t.alive && t.team===m.team && t.id!==m.id);
  let g=chooseGoal(s,api,m,foes); lastGoal=g;
  let w=waypoint(api,m,g),a=aim(m,w),h=threats(s,api,m),z=shot(s,api,m,foes);
  let d0=dist(m,w),escape=s.remaining*46<dist(m,center)+120;
  if (previous && dist(m,previous)<1.2 && d0>8)stuck++;else stuck=0;
  sensors(s,api,m,foes);
  let danger=allies.some(t=>dist(t,m)<85) || beams.length>0 || foes.some(t=>t.weapon==='laser'&&dist(m,t)<1070 || dist(m,t)<272);
  let face=foes.length?aim(m,foes[0]):m.angle;
  let armed=m.weapon==='laser';
  // 无交火时直接驱向路标，停车时对准最近对手。
  if (!danger && !h.length && !z && !escape && stuck<3) {
    if (d0<1.2) {
      previous={x:m.x,y:m.y,move:0};
      return {angle:face,move:0,fire:false};
    }
    let v=cos(a-m.angle)<0?-1:1;
    let b=v>0?a:wrap(a+PI);
    let throttle=abs(wrap(b-m.angle))>.91 ? 0.32:1;
    let mv=v*min(throttle,d0/10.8);
    previous={x:m.x,y:m.y,move:mv};
    return {angle:b,move:mv,fire:false};
  }
  let loss=0;
  let best=-Infinity,res={angle:0,move:0,fire:false};
  // 将开火、倒车、转向和全速前进放到同一套轨迹评估里。
  // 撞弹与出圈的代价远大于接近路标或瞄准的收益。
  function test(goal,move,shoot) {
    let p={x:m.x,y:m.y},ang=m.angle,threat=0,score=0;
    if (shoot) {
      if (z.laser)score+=z.now?(z.shield?100:845):67;
      else score+=(z.d<95?68:z.d<146?41:24)*(z.now?1:.49);
    }
    let heading=move<0?wrap(goal+PI):goal;
    score+=abs(move)*min(6,d0*.3)*cos(heading-a);
    if (previous && previous.move*move>0)score+=.8;
    if (!shoot && foes.length) {
      score+=(armed?14:d0<20?6:3)*cos(goal-face);
    }
    let n=h.length?(crowded?8:11):escape?9:4;
    for (let k=1;k<=n;k++) {
      let turn=clamp(wrap(goal-ang),-.384,.384);
      let dir=ang+turn*(abs(turn)<.13 ? 0.95:.61);
      ang=wrap(ang+turn);
      let px=p.x,py=p.y;
      glide(p,10.8*move*cos(dir),10.8*move*sin(dir));
      let x=p.x,y=p.y;
      if (h.length) {
        let j=2*k;
        if (h[j-1])threat=max(threat,bulletCost((x+px)*.5,(y+py)*.5,h[j-1],j-1,m.shield));
        if (h[j])threat=max(threat,bulletCost(x,y,h[j],j,m.shield));
      }
      if (s.remaining<17) {
        let margin=(s.remaining-k*.1)*46-len(x-640,y-320);
        if (margin<38)score-=max(0,38-margin)*.25+(margin<0?390:0);
      }
      if (k===1 || k===2 || k===4) {
        let d=dist(p,w);
        if (allies.length && s.remaining>1.5) {
          for (let t of allies)score-=max(0,44-dist(p,t))*.85;
        }
        score+=(d0-d)*(k===1?1:k===2 ? 0.6:.32);
        if (danger && k!==2)score-=(exposure(s,api,m,foes,p,k*.1)+(beams.length?laserDanger(p):0))*(k===1 ? 0.46:.77)*(escape ? 0.16:1);
      }
    }
    score-=threat;
    if (score>best) {best=score;loss=threat;res={angle:goal,move,fire:!!shoot && z.now}}
  }
  for (let v of [1,-1]) {
    test(v===1?a:wrap(a+PI),v,false);
    if (z && !(z.laser && z.now))test(z.angle,v,true);
    for (let i=crowded?-2:-3;i<=(crowded?2:3);i++)test(wrap(m.angle+.42*i),v,false);
  }
  test(z?z.angle:m.angle,0,!!z);
  if (!z && (armed || d0<22))test(face,0,false);
  if (d0<20)test(abs(wrap(a-m.angle))<1.57?a:wrap(a+PI),clamp(d0/10.8,0,1)*(cos(a-m.angle)<0?-1:1),false);
  // 当常规动作都被封住时，再试半速和急转。
  if (loss>90 && s.bullets.length<10 && beams.length<20) {
    for (let v of [1,-1]) {
      for (let da of [-.22,.22,-1.92,1.92])test(wrap(m.angle+da),v,false);
      for (let da of [-1.2,0,1.2])test(wrap(m.angle+da),v*.51,false);
    }
  }
  if (stuck>=3 && !h.length && !res.fire && d0>8 && (!danger || escape)) {
    let v=cos(a-m.angle)<0?-1:1;
    res={angle:v===1?a:wrap(a+PI),move:abs(cos(a-m.angle))>.68?v:0,fire:false}
  }
  previous={x:m.x,y:m.y,move:res.move};
  return res;
}
