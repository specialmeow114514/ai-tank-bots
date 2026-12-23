// Astra | 弹道擂台 v4 | 01 | 无圈加时
// 以队伍区分敌我。每局缓存迷宫通路，重新评估补给、交火与僵持风险。
// 激光由反射线校准。存在来弹时，在每条分支上单独跟踪自伤与护盾消耗。
// 所有移动方案均只执行下一拍。
// 坐标均为场地像素，角度为弧度，预测时间以秒计。
const PI=Math.PI, TAU=2*PI, sin=Math.sin, cos=Math.cos, atan=Math.atan2,
  min=Math.min, max=Math.max, abs=Math.abs, sqrt=Math.sqrt;
function clamp(x,a,b) {return x<a?a:x>b?b:x}
function wrap(a) {if (a>3*PI || a< -3*PI)a%=TAU;if (a>PI)a-=TAU;if (a< -PI)a+=TAU;return a}
function sq(x) {return x*x}
function len(x,y) {return sqrt(x*x+y*y)}
function dist(a,b) {return sqrt(sq(a.x-b.x)+sq(a.y-b.y))}
function aim(a,b) {return atan(b.y-a.y,b.x-a.x)}
let center,cols,rows,size,wallPad,ricPad,rule;
let nodes=[], barriers=[], lastGoal=null, memo=[], stuck=0, previous=null;
function cell(x,y) {return clamp((x/size)|0,0,cols-1)+cols*clamp((y/size)|0,0,rows-1)}
function index(p) {return cell(p.x,p.y)}
function init(s) {
  // 单元格的四向通路和附近的碰撞盒。
  rule=s.rules;
  cols=rule.cols;rows=rule.rows;size=rule.cell;
  center={x:rule.width/2,y:rule.height/2};
  wallPad=rule.radius+rule.wall*.5;ricPad=rule.shellRadius+rule.wall*.5;
  let R=[],D=[];
  for (let i=0;i<cols*rows;i++)nodes.push({x:size*(.5+i%cols),y:size*(.5+((i/cols)|0)),id:i,adj:[],walls:[]});
  for (let l of s.walls) {
    let x1=min(l[0],l[2]),y1=min(l[1],l[3]),x2=max(l[0],l[2]),y2=max(l[1],l[3]);
    if (x1===x2) {
      if (x1>0)for (let y=y1;y<y2;y+=size)R[cell(x1-1,y)]=true;
    }else{
      if (y1>0)for (let x=x1;x<x2;x+=size)D[cell(x,y1-1)]=true;
    }
    let w={x1:x1-wallPad,y1:y1-wallPad,x2:x2+wallPad,y2:y2+wallPad};
    barriers.push(w);
    for (let y=max(0,Math.floor(y1/size)-1);y<=min(rows-1,Math.floor(y2/size));y++)
      for (let x=max(0,Math.floor(x1/size)-1);x<=min(cols-1,Math.floor(x2/size));x++)nodes[cols*y+x].walls.push(w);
  }
  for (let i=0;i<cols*rows;i++) {
    if (i%cols<cols-1 && !R[i]) {nodes[i].adj.push(i+1);nodes[i+1].adj.push(i)}
    if (i<cols*(rows-1) && !D[i]) {nodes[i].adj.push(i+cols);nodes[i+cols].adj.push(i)}
  }
}

// 按需缓存绕墙到各格的最短步数。
function steps(id) {
  if (memo[id])return memo[id];
  let d=new Int16Array(nodes.length),q=[id];d.fill(999);d[id]=0;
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
  return max(d,.76*size*steps(index(p))[index(g)]+.18*d-18);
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
// 先争能赢的补给。没有优势时留在有退路的掩体处。
let shelter=null,relocate=-10;
function hide(s,api,m,foes,mid) {
  if (shelter && s.tick-relocate<7)return shelter;
  let best=-Infinity,g=mid;
  let home=steps(index(m));
  let urgent=foes.some(t=>t.weapon==='laser' && dist(m,t)<510);
  for (let j=0;j<nodes.length;j++) {
    let n=nodes[j],r=dist(n,center);
    if (home[j]>10)continue;
    let travelCost=home[j]*15+dist(m,n)*.20;
    let secure=700,crowd=0;
    for (let t of foes) {
      let d=dist(t,n);
      if (t.weapon==='laser')d-=400;
      secure=min(secure,d);
      crowd+=max(0,300-d);
    }
    let score=min(850,secure)*.98-crowd*.4-travelCost-(r*.02)-12*abs(n.adj.length-2);
    if (urgent)score+=min(600,secure)*.36;
    if (n===shelter)score+=28;
    if (score>best) {best=score;g=n}
  }
  relocate=s.tick;
  return shelter=g;
}
let reserveBeam=false;
function chooseGoal(s,api,m,foes) {
  let mid=nodes[index(m)];
  let duel=foes.length===1, chase=duel && (s.time>32 || s.idle>28) || s.idle>85;
  let armed=m.weapon==='laser',guard=m.shield>1.5;
  let hazards=foes.filter(t=>t.weapon==='laser' || s.items.some(i=>i.type==='laser' && dist(t,i)<125 && dist(m,i)>dist(t,i)+24));
  reserveBeam=armed && !duel && s.idle<50 && dist(m,foes[0])>135 && !hazards.length;
  let best=0,g=null;
  for (let a of s.items) {
    if (a.type!=='shield' && armed)continue;
    let d=travel(m,a);
    if (allies.some(t=>travel(t,a)+45<d))continue;
    if (d>(s.remaining-5)*80)continue;
    let value=a.type==='laser'?1730:a.type==='shield'?870:m.weapon==='normal'?(s.time>29?980:350):0;
    if (a.type==='shield' && m.shield>d/96+1.8)value-=520;
    let nearer=Infinity;
    for (let t of foes)nearer=min(nearer,travel(t,a)-(t.weapon==='laser' && !guard?160:0));
    let score=value-d-clamp((d-5-nearer)*4.8,0,1130);
    if (!guard && !armed)score-=max(0,160-nearer)*.31;
    if (!guard && foes.some(t=>t.weapon==='laser' && dist(t,a)<440 && d>120))score-=440;
    if (lastGoal && dist(a,lastGoal)<1)score+=72;
    if (d<100)score+=175;
    if (!guard && !armed && hazards.length) {
      for (let t of hazards) {
        if (d>125 && (dist(t,a)<550 || dist(t,m)<430 && dist(t,a)<dist(t,m)))score-=950;
      }
    }
    if (score>best) {best=score;g=a}
  }
  if (g && (!armed || !guard && best>385))return g;
  if (reserveBeam || (!guard && !armed && hazards.length && !chase))return hide(s,api,m,hazards.length?hazards:foes,mid);
  if ((chase || armed || m.shield>3) && foes.length) {
    let target=foes[0],mnd=Infinity;
    for (let t of foes) {
      let d=travel(m,t)+(t.shield>1.5?170:0);
      if (!guard && t.weapon==='laser')d+=160;
      if (d<mnd) {mnd=d;target=t}
    }
    if (chase || guard || target.weapon!=='laser' && armed)return target;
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
      arr[k].push(x,y,b.id);
    }
  }
  return arr;
}
// 把目标依次关于可反射的墙面作镜像，求一次反射的候选角。
// 最终仍由裁判的 trace 核验遮挡、墙角和后续反射。
let planes=null;
function mirrors(from,to,margin) {
  if (!planes) {
    planes=[];
    for (let i=0;i<cols+rows+2;i++)planes.push([]);
    for (let l of barriers) {
      let x1=l.x1+wallPad,x2=l.x2-wallPad,y1=l.y1+wallPad,y2=l.y2-wallPad;
      if (abs(x1-x2)<1) {
        planes[Math.round(x1/size)].push(y1-(ricPad-.01),y2+(ricPad-.01));
        planes[cols+1+Math.round(y1/size)].push(x1-(ricPad-.01),x1+(ricPad-.01));
        planes[cols+1+Math.round(y2/size)].push(x2-(ricPad-.01),x2+(ricPad-.01));
      }else{
        planes[cols+1+Math.round(y1/size)].push(x1-(ricPad-.01),x2+(ricPad-.01));
        planes[Math.round(x1/size)].push(y1-(ricPad-.01),y1+(ricPad-.01));
        planes[Math.round(x2/size)].push(y2-(ricPad-.01),y2+(ricPad-.01));
      }
    }
  }
  let angles=[];
  for (let i=0;i<planes.length;i++) {
    let vert=i<=cols,edge=(vert?i:i-cols-1)*size;
    let a=vert?from.x:from.y,b=vert?to.x:to.y;
    let c=vert?from.y:from.x,d=vert?to.y:to.x;
    let sign=a<edge?-1:1;
    edge+=sign*ricPad;
    let near=sign*(a-edge),far=sign*(b-edge);
    if (near<.1 || far< -margin)continue;
    let total=near+max(far,1);
    if (sq(total)+sq(d-c)>sq(rule.laserRange+2+margin))continue;
    let f=near/total,at=c+(d-c)*f;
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
// 将每个掠过目标的反射段展开回起点坐标，再对修正角复算完整光路。
let previousRay=null;
function laserShot(s,api,m,foes) {
  let best=null,score=-1000,tries=0;
  let wait=max(1,Math.round(60*m.cooldown));
  let extra=[],seen=new Set(),expanding=true;
  let tense=crowded || foes.some(t=>t.weapon==='laser' && dist(m,t)<635);
  let limit=tense?86:140;
  function ray(a) {
    if (tries>=limit)return;
    let key=Math.round(wrap(a)*10000);
    if (seen.has(key))return;
    seen.add(key);
    tries++;
    a=key*.0001;
    let turn=abs(wrap(a-m.angle)),frames=max(wait,Math.ceil(turn/.064)),dt=frames/60;
    let now=turn<=.38392 && wait<=6;
    let path=api.trace(m.x,m.y,a,rule.laserRange,3);
    for (let i=1;i<path.length;i++) {
      let u=path[i-1],v=path[i],dx=v.x-u.x,dy=v.y-u.y,l=len(dx,dy);
      if (l<.0001)continue;
      dx/=l;dy/=l;
      let front=1e6,hit=null,err=0,solid=false;
      for (let t of s.tanks) {
        if (!t.alive || t.id===m.id && i===1)continue;
        let x=t.x-u.x,y=t.y-u.y;
        let r=clamp(x*dx+y*dy,0,l),d2=sq(x-dx*r)+sq(y-dy*r);
        if (t.team===m.team) {
          if (d2<sq(t.id===m.id?18.4:28))return;
          continue;
        }
        let shift=min(dt*.59,.105);
        let px=x+t.vx*shift,py=y+t.vy*shift;
        let h=clamp(px*dx+py*dy,0,l),e=sq(px-h*dx)+sq(py-h*dy);
        if (expanding && i>1 && e>6 && e<4900 && u.d+h>35 && extra.length<57) {
          let side=py*dx-px*dy;
          let correct=wrap(a+atan(i%2===0?-side:side,u.d+px*dx+py*dy));
          let off=abs(wrap(correct-m.angle));
          extra.push({a:correct,q:off*11+e*.002+(off>.384?22:0)+(t.shield>.2?18:0)});
        }
        if (e>sq(now?15.7:20.8))continue;
        let z=h-sqrt(max(0,302.76-e));
        if (z<front) {front=z;hit=t;err=.68*sqrt(e)+.32*sqrt(d2);solid=sqrt(d2)+108*dt<17.3}
      }
      if (hit) {
        if (now && !solid) {
          for (let j=i+1;j<path.length;j++) {
            if (segmentDistance(m,path[j-1],path[j])<19)return;
            for (let t of allies)if (segmentDistance(t,path[j-1],path[j])<29)return;
          }
        }
        let d=dist(m,hit),shield=hit.shield>dt+.001;
        if (shield && d>95 && s.remaining>2.8 && hit.weapon!=='laser')return;
        let q=(now?880:193)+(hit.weapon==='laser'?85:0)-turn*(now?106:41)-err*(now?5:1.5)-i*3-(u.d+front)*.018;
        if (shield)q-=290;
        if (q>score) {score=q;best={angle:a,d,laser:true,now,shield,miss:err,solid}}
        return;
      }
    }
  }
  if (previousRay!==null)ray(previousRay);
  for (let t of foes)if (dist(m,t)<1170) {
    let a=aim(m,t),dt=clamp(abs(wrap(a-m.angle))/3.84,.017,.1);
    let b=atan(t.y-m.y+t.vy*dt*.62,t.x-m.x+t.vx*dt*.62);
    ray(b);ray(a);
    if (abs(wrap(b-m.angle))>.38)ray(m.angle+clamp(wrap(b-m.angle),-.3837,.3837));
  }
  let n=tense?16:22;
  if (score<865)for (let i=0;i<=2*n;i++) {
    let a=m.angle+(i%2===0?1:-1)*Math.ceil(i/2)*.3836/n;
    ray(a);
    if (score>885)break;
  }
  if (score<817) {
    let probes=0;
    for (let t of foes) {
      if (dist(m,t)>1165)continue;
      for (let b of mirrors(m,t,13)) {
        if (++probes>(tense?14:24))break;
        ray(b);
      }
      if (probes>(tense?14:24))break;
    }
  }
  if (score<740) {
    let n=tense?20:45;
    for (let i=0;i<n;i++)ray(m.angle+.39+(i+(s.tick*.6180339%1))*(TAU-.78)/n);
  }
  if (extra.length && score<862) {
    expanding=false;
    extra.sort((a,b)=>a.q-b.q);
    for (let i=0;i<extra.length && i<(tense?15:21);i++)ray(extra[i].a);
  }
  previousRay=best?best.angle:null;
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
// 贴身战用炮口能及时转到的边缘射线，留散射侧弹的角度。
function snapAim(s,api,m,foes) {
  if (m.weapon==='laser' || m.cooldown>.101 || m.ammo<(m.weapon==='spread'?3:1))return null;
  let best=null,top=-1e6;
  let spread=m.weapon==='spread';
  for (let t of foes) {
    let d=dist(t,m);
    if (d>(spread?144:108) || t.shield>.4 && d>74)continue;
    let dx=t.x-m.x,dy=t.y-m.y;
    let a=aim(m,t),diff=abs(wrap(a-m.angle));
    if (diff>1.23)continue;
    let lag=max(.0167,min(.10,diff/3.84),m.cooldown);
    let p=t,eta=0;
    for (let j=0;j<3;j++) {
      eta=lag+clamp((dist(p,m)-17)/140,.04,.48);
      p=project(t,min(.35,eta*(j===2 ? 0.70:.88)));
    }
    for (let k=spread?-1:0;k<=(spread?1:0);k++) {
      for (let i=0;i<2;i++) {
        let pt=i===0?p:t;
        let da=clamp(wrap(aim(m,pt)-m.angle-.19*k),-.3837,.3837);
        let b=wrap(m.angle+da),c=b+.19*k;
        let nx=cos(c),ny=sin(c);
        let q=dx*nx+dy*ny;
        let q2=(p.x-m.x)*nx+(p.y-m.y)*ny;
        if (q<10 || q2<1)continue;
        let miss=abs(dx*ny-dy*nx),lead=abs((p.x-m.x)*ny-(p.y-m.y)*nx);
        let e=(lead*.67+miss*.33);
        if (lead>17 && miss>15 || e>22)continue;
        let length=max(5,min(q,q2)-6);
        if (!api.clear(m.x,m.y,m.x+nx*length,m.y+ny*length,3))continue;
        let score=198-d-e*2.1-abs(da)*28-abs(k)*3+(t.weapon==='laser'?15:0);
        if (score>top) {top=score;best={angle:b,laser:false,now:true,d,rapid:true}}
      }
    }
  }
  return best && safeShot(s,api,m,best.angle,spread)?best:null;
}

// 从掩体后跨越多面墙压制敌车。仅当角度纠偏后仍有通路才保留炮口方向。
let cannonLock=null;
function bombard(s,api,m,t) {
  let limit=crowded?12:40,reach=min(671,s.remaining*140),d=dist(m,t);
  if (d>reach || d<88 || m.ammo<(m.weapon==='spread'?3:1) || m.cooldown>.21)return null;
  let top=-1e9,best=null,extra=[],seen=new Set(),spread=m.weapon==='spread';
  let target=project(t,min(.51,d*.0021));
  function check(a,modify) {
    let code=Math.round(wrap(a)*10000);
    if (seen.has(code))return;
    seen.add(code);
    a=code*.0001;
    let turn=abs(wrap(a-m.angle)),now=turn<.3838 && m.cooldown<=.1001;
    let p=api.trace(m.x,m.y,a,reach,10),line=null;
    if (p.length<2 || p[1].d<20)return;
    for (let i=1;i<p.length;i++) {
      let u=p[i-1],v=p[i],l=v.d-u.d;
      if (l<.001)continue;
      let dx=(v.x-u.x)/l,dy=(v.y-u.y)/l;
      if (i>1 && segmentDistance(m,u,v)<(u.d<130?29:22))return;
      for (let j=0;j<2;j++) {
        let e=j===0?t:target;
        if (j && abs(t.vx)+abs(t.vy)<8)break;
        let x=e.x-u.x,y=e.y-u.y,r=x*dx+y*dy;
        if (r< -12 || r>l+12)continue;
        let side=y*dx-x*dy,miss=abs(side),range=u.d+r;
        if (modify && miss>4 && miss<48 && extra.length<12 && range>60)extra.push(a+atan(i%2===0?-side:side,range));
        if (miss>16 || range<55)continue;
        let q=210-.17*range-28*turn-miss*1.45-i*3+(now?28:0)+(j?3:0);
        if (line===null || q>line.q)line={q,angle:a,d:range,laser:false,bank:true,now,volley:true};
      }
    }
    if (line && line.q>top){best=line;top=line.q}
  }
  if (cannonLock!==null)check(cannonLock,true);
  check(aim(m,t),true);check(aim(m,target),true);
  if (!crowded) {
    let n=0;
    for (let a of mirrors(m,t,9)) {check(a,true);if (++n>=8)break}
  }
  for (let i=0;i<limit;i++) {
    let offset=(s.tick*.6180339)%1;
    if (i<limit/2)check(m.angle+.765*((i+offset)*2/limit-.5),true);
    else check(m.angle+TAU*((i+offset)*2/limit-1),true);
  }
  for(let a of extra)check(a,false);
  if (best && best.now && !safeShot(s,api,m,best.angle,spread))best=null;
  cannonLock=best?best.angle:null;
  return best;
}

function shot(s,api,m,foes) {
  let spread=m.weapon==='spread';
  if (m.weapon==='laser') {
    if (reserveBeam || m.cooldown>.31 || !m.ammo)return null;
    return laserShot(s,api,m,foes);
  }
  if (m.cooldown>.30 || m.ammo<(spread?3:1))return null;
  if (s.items.some(i=>i.type==='laser' && dist(m,i)<62))return null;
  if (s.idle>55 && !lastGoal.type && dist(m,foes[0])>135 && m.ammo>1 && !crowded) {
    let volley=bombard(s,api,m,foes[0]);
    if (volley && (volley.now || s.tick-lastShot>14))return volley;
  }
  let best=null,value=-Infinity,probe=0;
  for (let t of foes) {
    let d=dist(m,t);
    if (d>365)continue;
    if (d>100 && s.items.some(i=>i.type==='laser' && dist(m,i)<68))continue;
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
  if (best && best.now && !safeShot(s,api,m,best.angle,spread))best=null;
  if ((!best || !best.now) && foes.length && dist(m,foes[0])<74 && m.cooldown<=.1) {
    // 只在中心线尚未对准时试探擦边射击，保留原有的截击优先级。
    let edge=snapAim(s,api,m,foes);
    if (edge) return edge;
  }
  return best;
}

// 看敌方炮口、装填及视线。对即将暴露的位置也计入代价。
function exposure(s,api,m,foes,p,time) {
  if (m.shield>time+.12)return 0;
  let cost=0;
  for (let t of foes) {
    let laser=t.weapon==='laser' && t.ammo>0;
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
    if (t.weapon!=='laser' || t.ammo<1 || t.cooldown>.3 || dist(m,t)>850)continue;
    let nx=0;
    for (let j=0;j<(crowded?15:31);j++) {
      if (++probes>58)return;
      let off=j===0?0:(j%2?1:-1)*((j+1)>>1)*.036;
      let a=t.angle+off;
      let p=api.trace(t.x,t.y,a,rule.laserRange,3);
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

// 受火力威胁时，先模拟一拍，再从不同姿态继续搜索。每条线路独立结算护盾。
function impact(n,list,k,shield) {
  for (let i=0;i<list.length;i+=3) {
    let dx=n.x-list[i],dy=n.y-list[i+1],ds=dx*dx+dy*dy;
    if (ds>1225)continue;
    let id=list[i+2];
    if (n.used===id)continue;
    let d=sqrt(ds);
    let p=sq(max(0,32-d))*.35;
    if (d<18.35) {
      if (shield>k*.05+.009 && n.used===null) {
        n.used=id;
        p=100;
      }else p=6300+(18.35-d)*28;
    }else if (d<21)p+=65;
    n.harm=max(n.harm,p*(1.1-k*.038));
  }
}
function myCloud(m,api,n,a,v) {
  let f=clamp(max(Math.ceil(abs(wrap(a-m.angle))/.064),Math.round(m.cooldown*60)),1,6);
  let px=m.x+(n.x-m.x)*f/6,py=m.y+(n.y-m.y)*f/6;
  let list=[],spread=m.weapon==='spread',skip=(f-1)*140/60;
  for (let j=spread?-1:0;j<=(spread?1:0);j++) {
    let p=api.trace(px,py,a+j*.19,155,7);
    let i=2;
    for (let k=1;k<=22;k++) {
      let d=7*k-skip;
      while (i<p.length && p[i].d<d)i++;
      if (i>=p.length)break;
      let q=p[i-1],z=p[i];
      if (d<q.d)continue;
      let r=(d-q.d)/max(.0001,z.d-q.d);
      let x=q.x+r*(z.x-q.x),y=q.y+r*(z.y-q.y);
      if (sq(x-m.x)+sq(y-m.y)>sq(5.4*k+36))continue;
      if (!list[k])list[k]=[];
      list[k].push(x,y,-5+j);
    }
  }
  return list;
}
function dodge(s,api,m,foes,w,g,h,z,danger) {
  let rem=s.remaining,goal=aim(m,w),d0=dist(m,w);
  let prize=g.type && rem>10;
  let drive=prize?2.26:s.idle>98?2.5:1;
  let nearest=foes[0],face=nearest?aim(m,nearest):goal;
  let contact=s.tanks.filter(t=>t.alive && t.id!==m.id && dist(t,m)<105);
  let lim=crowded?14:min(22,max(10,h.length-1));
  let options=[];
  function step(n,a,v,from,to) {
    for (let k=from;k<=to;k++) {
      let da=clamp(wrap(a-n.h),-.192,.192),dir=n.h+da*(abs(da)<.09 ? 0.95:.68);
      n.h=wrap(n.h+da);
      if (v) {
        let ox=n.x,oy=n.y;
        glide(n,5.4*v*cos(dir),5.4*v*sin(dir));
        if (contact.length && k<=9) {
          for (let t of contact)if (sq(n.x-t.x)+sq(n.y-t.y)<825) {n.x=ox;n.y=oy;break}
        }
      }
      if (h[k])impact(n,h[k],k,m.shield);
      if (n.self && n.self[k])impact(n,n.self[k],k,m.shield);
    }
  }
  function offer(a,v,shoot) {
    let fire=!!shoot && !!z.now;
    let n={x:m.x,y:m.y,h:m.angle,cmd:{angle:a,move:v,fire},harm:0,cost:0,self:null,used:null};
    step(n,a,v,1,2);
    if (shoot) {
      if (z.laser)n.cost-=fire?(z.shield?145:1450):79;
      else {
        n.cost-=(z.d<82?69:z.d<150?38:22)*(fire?1:.33)*(prize && z.d>90 ? 0.52:1);
        if (fire) {
          n.self=myCloud(m,api,n,a,v);
          if (n.self[2])impact(n,n.self[2],2,m.shield);
          if (n.self.length>3)lim=max(lim,crowded?14:18);
        }
      }
    }
    if (previous && previous.move*v<0)n.cost+=1.6;
    n.cost+=drive*(dist(n,w)-d0)*1.54;
    n.cost-=cos(wrap(face-n.h))*(m.weapon==='laser'?19:5);
    if (danger) {
      n.cost+=(exposure(s,api,m,foes,n,.1)+(beams.length?laserDanger(n):0))*.91;
    }
    n.rank=n.cost+n.harm;
    options.push(n);
  }
  for (let v of [1,-1]) {
    offer(v>0?goal:wrap(goal+PI),v,false);
    for (let j=-2;j<=2;j++)offer(wrap(m.angle+.192*j),v,false);
    if (z && !(z.laser && z.now))offer(z.angle,v,true);
    if (d0<18)offer(v>0?goal:wrap(goal+PI),v*min(1,d0/10.8),false);
  }
  offer(face,0,false);
  if (z)offer(z.angle,0,true);
  offer(wrap(m.angle+.384),0,false);offer(wrap(m.angle-.384),0,false);
  function cmp(a,b) {return a.rank-b.rank}
  let count=crowded?4:(beams.length || s.bullets.length>8 || (m.weapon==='laser' && foes.length>2))?5:8;
  for (let k=3;k<=lim;k+=5) {
    let keep=[],next=[],end=min(lim,k+4);
    options.sort(cmp);
    outer:for (let n of options) {
      for (let p of keep)if (n.cmd.fire===p.cmd.fire && abs(n.x-p.x)+abs(n.y-p.y)<8 && abs(wrap(n.h-p.h))<.36)continue outer;
      keep.push(n);
      if (keep.length>=count)break;
    }
    for (let p of keep) {
      for (let j=0;j<7;j++) {
        let v=j===6?0:j<3?1:-1;
        let a=wrap(p.h+(j%3-1)*.98);
        let n={x:p.x,y:p.y,h:p.h,cmd:p.cmd,harm:p.harm,cost:p.cost,self:p.self,used:p.used};
        step(n,a,v,k,end);
        let progress=dist(n,w)-d0;
        if (k===3) {
          n.cost+=drive*progress*.46;
          if (danger)n.cost+=(exposure(s,api,m,foes,n,.35)+(beams.length?laserDanger(n):0))*.49;
        }
        n.rank=n.harm+n.cost+drive*progress*.11;
        next.push(n);
      }
    }
    options=next;
  }
  options.sort(cmp);
  return options[0].cmd;
}

// 计算实际开火帧的出膛位置。排除短程回弹和沿途友伤。
function holdFire(s,api,m,cmd,foes) {
  if (!cmd.fire || m.weapon==='laser')return false;
  if (s.time<15 && !allies.length)return false;
  let diff=abs(wrap(cmd.angle-m.angle));
  let frames=clamp(max(Math.ceil(diff/.064),Math.round(m.cooldown*60)),1,6);
  let origin={x:m.x,y:m.y},a=m.angle;
  for (let i=0;i<frames;i++) {
    a=wrap(a+clamp(wrap(cmd.angle-a),-.064,.064));
    glide(origin,1.8*cmd.move*cos(a),1.8*cmd.move*sin(a));
  }
  let close=foes.length && dist(m,foes[0])<96,spread=m.weapon==='spread';
  let time=min(4.8,s.remaining-.03);
  if (time<=.02)return true;

  for (let j=spread?-1:0;j<=(spread?1:0);j++) {
    let path=api.trace(origin.x,origin.y,cmd.angle+j*.19,time*140,10);
    if (path.length>1 && path[1].bounce && path[1].d<20)return true;
    for (let i=1;i<path.length;i++) {
      let u=path[i-1],v=path[i];
      for (let t of allies)if (segmentDistance(t,u,v)<25)return true;
      if (i<2)continue;
      let here=segmentDistance(origin,u,v);
      if (u.d<75 && here<24)return true;
      if (close || m.shield>1.2)continue;
      if (u.d<135 && here<27)return true;

    }
  }
  return false;
}

// 以两秒位移和实际开火记录检测原地摆动。先转入相邻通道，随后沿最短路径接敌。
let anchor=null,lastShot=-100,force=0,sideStep=null;
function pressure(s,api,m,foes,g) {
  if (g.type || (foes.length>1 && s.idle<54) || s.idle<12) {
    anchor=null;force=0;sideStep=null;return null;
  }
  if (!anchor || dist(m,anchor)>65)anchor={x:m.x,y:m.y,t:s.tick};
  let t=foes[0],d=dist(m,t);
  if (!force && s.tick-anchor.t>34 && s.tick-lastShot>17 && d>70 && s.idle>48) {
    let i=index(m),route=steps(index(t)),v=-Infinity;
    for (let j of nodes[i].adj) {
      let q=nodes[j],u=-route[j]*47+q.adj.length*9;
      if (api.clear(q.x,q.y,t.x,t.y,3))u+=41;
      if (dist(q,m)<34)u-=25;
      if (u>v){v=u;sideStep=q}
    }
    force=19;anchor=null;
  }
  if (!force)return null;
  force--;
  if (sideStep && force>7 && dist(m,sideStep)>14)return sideStep;
  sideStep=null;
  let path=api.path(m.x,m.y,t.x,t.y);
  for (let p of path)if (dist(m,p)>10)return p;
  return t;
}

function plan(s, api) {
  crowded=s.bullets.length>=10;
  if (!nodes.length)init(s);
  let m=s.me,foes=s.tanks.filter(t=>t.alive && t.team!==m.team).sort((a,b)=>dist(a,m)-dist(b,m));
  allies=s.tanks.filter(t=>t.alive && t.team===m.team && t.id!==m.id);
  if (!foes.length)return {angle:m.angle,move:0,fire:false};
  let g=chooseGoal(s,api,m,foes); lastGoal=g;
  let override=pressure(s,api,m,foes,g);
  let w=override || waypoint(api,m,g),a=aim(m,w),h=threats(s,api,m),z=shot(s,api,m,foes);
  currentFoes=foes;
  if (z && z.volley && !h.length && !override && s.idle<97 && !foes.some(t=>t.weapon==='laser')) {
    previous={x:m.x,y:m.y,move:0};
    return {angle:z.angle,move:0,fire:z.now};
  }
  let d0=dist(m,w),press=s.idle>94 || !!override;
  if (previous && dist(m,previous)<1.2 && d0>8)stuck++;else stuck=0;
  sensors(s,api,m,foes);
  let danger=allies.some(t=>dist(t,m)<85) || beams.length>0 || foes.some(t=>t.weapon==='laser' && dist(m,t)<1070 || dist(m,t)<272);
  let face=foes.length?aim(m,foes[0]):m.angle;
  let armed=m.weapon==='laser';
  if (h.length || dist(m,foes[0])<90) {
    let result=dodge(s,api,m,foes,w,g,h,z,danger);
    previous={x:m.x,y:m.y,move:result.move};
    return result;
  }
  // 无交火时直接驱向路标，停车时对准最近对手。
  if (!danger && !z && !press && stuck<3) {
    if (d0<1.2) {
      previous={x:m.x,y:m.y,move:0};
      return {angle:face,move:0,fire:false};
    }
    let v=cos(a-m.angle)<0?-1:1;
    let b=v>0?a:wrap(a+PI);
    let throttle=abs(wrap(b-m.angle))>1.17 ? 0.53:1;
    let mv=v*min(throttle,d0/10.8);
    previous={x:m.x,y:m.y,move:mv};
    return {angle:b,move:mv,fire:false};
  }
  let racing=g.type && d0>15 && s.remaining>10;
  let best=-Infinity,res={angle:0,move:0,fire:false};
  // 将开火、倒车、转向和全速前进放到同一套轨迹评估里。
  // 撞弹的代价远大于接近路标或瞄准的收益。
  function test(goal,move,shoot) {
    let p={x:m.x,y:m.y},ang=m.angle,score=0;
    if (shoot) {
      if (z.laser)score+=z.now?(z.shield?100:1280):90;
      else score+=(z.d<86?82:z.d<146?36:23)*(z.now?1:.49)*(racing && z.d>92 ? 0.55:1);
    }
    let heading=move<0?wrap(goal+PI):goal;
    score+=abs(move)*min(6,d0*.3)*cos(heading-a);
    if (previous && previous.move*move>0)score+=.8;
    if (!shoot && foes.length) {
      score+=(armed?14:d0<20?6:3)*cos(goal-face);
    }
    let n=press?9:4;
    for (let k=1;k<=n;k++) {
      let turn=clamp(wrap(goal-ang),-.384,.384);
      let dir=ang+turn*(abs(turn)<.13 ? 0.95:.61);
      ang=wrap(ang+turn);
      glide(p,10.8*move*cos(dir),10.8*move*sin(dir));
      let x=p.x,y=p.y;

      if (k===1 || k===2 || k===4) {
        let d=dist(p,w);
        if (allies.length && s.remaining>1.5) {
          for (let t of allies)score-=max(0,44-dist(p,t))*.85;
        }
        score+=(racing?2.39:press?2.1:1)*(d0-d)*(k===1?1:k===2 ? 0.6:.32);
        if (danger && k!==2)score-=(exposure(s,api,m,foes,p,k*.1)+(beams.length?laserDanger(p):0))*(k===1 ? 0.46:.77)*(press ? 0.16:1);
      }
    }
    if (score>best) {best=score;res={angle:goal,move,fire:!!shoot && z.now}}
  }
  for (let v of [1,-1]) {
    test(v===1?a:wrap(a+PI),v,false);
    if (z && !(z.laser && z.now))test(z.angle,v,true);
    for (let i=crowded?-2:-3;i<=(crowded?2:3);i++)test(wrap(m.angle+.42*i),v,false);
  }
  test(z?z.angle:m.angle,0,!!z);
  if (!z && (armed || d0<22))test(face,0,false);
  if (d0<20)test(abs(wrap(a-m.angle))<1.57?a:wrap(a+PI),clamp(d0/10.8,0,1)*(cos(a-m.angle)<0?-1:1),false);
  if ((stuck>=3 || override && d0>20) && !res.fire && d0>8 && (!danger || press || stuck>10 && foes.length===1)) {
    let v=cos(a-m.angle)<0?-1:1;
    res={angle:v===1?a:wrap(a+PI),move:abs(cos(a-m.angle))>.68?v:0,fire:false}
  }
  previous={x:m.x,y:m.y,move:res.move};
  return res;
}

// 最后核验开火帧。非激光弹检查三路散射和回程。
let currentFoes;
function decide(s, api) {
  let cmd=plan(s,api);
  if (!cmd || !Number.isFinite(cmd.angle) || !Number.isFinite(cmd.move)) {
    return {angle:s.me.angle,move:0,fire:false};
  }
  if (holdFire(s,api,s.me,cmd,currentFoes))cmd.fire=false;
  if (cmd.fire)lastShot=s.tick;
  return {angle:wrap(cmd.angle),move:clamp(cmd.move,-1,1),fire:!!cmd.fire};
}
