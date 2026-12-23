// Fable | 弹道擂台 03
// 只保留本局的地图、路径缓存和上一拍的意图。所有预测均以决策时刻为起点。
const PI=Math.PI, TAU=2*PI, C=Math.cos, S=Math.sin, at=Math.atan2, abs=Math.abs, sqrt=Math.sqrt;
function wrap(a){return a>PI?a-TAU:a< -PI?a+TAU:a}
function cap(a,x,b){return x<a?a:x>b?b:x}
function sq(x){return x*x}
function dist(a,b){return sqrt(sq(a.x-b.x)+sq(a.y-b.y))}
function dir(a,b){return at(b.y-a.y,b.x-a.x)}
let U,NC,NR,total,pad,R;
let walls,dest,oldMove=0,oldAngle=0,adj,cells,fromId=-1,par,steps;
function cell(x,y){return cap(0,Math.floor(x/U),NC-1)+NC*cap(0,Math.floor(y/U),NR-1)}
// 从本局规则构建可通行图及墙体碰撞边界。
function prep(s){
    const r=s.rules;
    NC=r.cols;NR=r.rows;U=r.cell;total=NC*NR;R=r.radius;pad=R+r.wall/2;
    walls=[];adj=[];cells=[];
    let vert=new Uint8Array(total+NC),horz=new Uint8Array(total+NC);
    for(let [x,y,u,v] of s.walls){
        walls.push([x-pad,y-pad,u+pad,v+pad]);
        if(x===u){for(let i=y;i<v;i+=U)vert[Math.round(i/U)*NC+Math.round(x/U)]=1}
        else for(let i=x;i<u;i+=U)horz[Math.round(y/U)*NC+Math.round(i/U)]=1;
    }
    for(let i=0;i<total;i++){
        let a=[];adj.push(a);
        if(i%NC>0&&!vert[i])a.push(i-1);
        if(i%NC<NC-1&&!vert[i+1])a.push(i+1);
        if(i>=NC&&!horz[i])a.push(i-NC);
        if(i<total-NC&&!horz[i+NC])a.push(i+NC);
        cells.push({x:(i%NC+.5)*U,y:(Math.floor(i/NC)+.5)*U,id:i});
    }
    steps=new Int16Array(total);par=new Int16Array(total);
}
function bfs(src){
    if(fromId===src)return;
    fromId=src;steps.fill(999);
    let q=[src];steps[src]=0;par[src]=-1;
    for(let i=0;i<q.length;i++){
        let k=q[i],a=adj[k];
        for(let j=0;j<a.length;j++){
            let t=a[j];if(steps[t]<999)continue;
            par[t]=k;steps[t]=steps[k]+1;q.push(t);
        }
    }
}
function cost(m,p){
    let d=dist(m,p),k=cell(p.x,p.y);
    if(!steps[k])return d;
    return Math.max(d,steps[k]*55+dist(p,cells[k])*.5);
}
function route(m,p,api){
    let radius=R-.03;
    if(api.clear(m.x,m.y,p.x,p.y,radius))return p;
    let k=cell(p.x,p.y);
    if(steps[k]>=999)return cells[fromId];
    while(steps[k]>5)k=par[k];
    while(k!==fromId){
        let c=cells[k];
        if(api.clear(m.x,m.y,c.x,c.y,radius))return c;
        if(steps[k]===1)return {x:(cells[fromId].x+c.x)/2,y:(cells[fromId].y+c.y)/2};
        k=par[k];
    }
    return cells[fromId];
}
// 按补给所在格缓存反向距离，比较各车到达时间，避免朝着死路抢补给。
const lootMaps=[];
function travel(e,p){
    const from=cell(e.x,e.y),src=cell(p.x,p.y);
    if(from===src)return dist(e,p);
    let d=lootMaps[src];
    if(!d){
        d=lootMaps[src]=new Int16Array(total);d.fill(500);
        let q=[src];d[src]=0;
        for(let i=0;i<q.length;i++){
            let k=q[i],ar=adj[k];
            for(let j=0;j<ar.length;j++){
                let t=ar[j];if(d[t]<500)continue;
                d[t]=d[k]+1;q.push(t);
            }
        }
    }
    let best=1e5,ar=adj[from];
    for(let j=0;j<ar.length;j++){
        let k=ar[j];
        if(d[k]<d[from]){
            let a=abs(wrap(dir(e,cells[k])-e.angle));
            best=Math.min(best,dist(e,cells[k])+d[k]*55+9*Math.min(a,PI-a));
        }
    }
    return Math.max(best,dist(e,p));
}
let bunker=null,safeTick=-20,pressure=0,quarry=-1;
function chooseGoal(s,api,foes,guns){
    let m=s.me,solo=foes.length===1,armed=m.weapon==='laser';
    bfs(cell(m.x,m.y));
    let g=null,best=0;
    pressure=cap(0,(s.idle-49)/53,1);
    if(guns.length&&!solo&&!armed)pressure=cap(0,(s.idle-95)/21,1);
    for(let p of s.items){
        if(armed&&foes.length>1&&s.idle<45&&travel(m,p)>245)continue;
        if(armed&&p.type!=='shield'||p.type==='spread'&&(m.weapon!=='normal'||!solo))continue;
        let d=travel(m,p),v=p.type==='shield'?(m.shield>3?140:675):p.type==='laser'?1510:320;
        if(d>s.remaining*60)continue;
        if(dest&&dist(dest,p)<1)v+=85;
        v-=d;
        let rival=1e6;
        for(let e of foes)rival=Math.min(rival,travel(e,p));
        if(rival+15<d){
            v-=290+Math.min(490,2*(d-rival));
            if(p.type==='laser'&&rival<440&&m.shield<2)v-=1200;
        }
        if(d<95&&d<=rival+12)v+=235;
        for(let e of guns){
            let de=dist(e,p);
            if(de<Math.min(645,e.d+60)){
                v-=p.type==='shield'&&d<180?50:p.type==='laser'&&d<150?100:700;
                if(de<285&&d>150)v-=500;
            }
        }
        if(v>best){best=v;g=p}
    }
    let hide=!solo&&s.idle<57||guns.length&&!armed&&m.shield<1.4&&s.remaining>(solo?34:16);
    if(!g&&hide){
        if(!bunker||s.tick-safeTick>=12){
            let bv=-1e9;safeTick=s.tick;
            for(let i=0;i<total;i++){
                let c=cells[i],d=steps[i]*55;
                if(d>700||adj[i].length<2)continue;
                let de=980;
                for(let e of foes)de=Math.min(de,dist(c,e)*(e.weapon==='laser'?1:1.45));
                let v=Math.min(guns.length?940:670,de)*1.4-.5*d+(adj[i].length===2?25:0);
                if(v>bv){bv=v;bunker=c}
            }
        }
        g=bunker;
    }else safeTick=-20;
    if(!g){
        let low=1e9;
        for(let e of foes){
            let z=cost(m,e)+(e.shield>1.5?225:0)-(e.id===quarry?105:0)+(e.weapon==='laser'?(armed?-310:390):0);
            if(z<low){g=e;low=z}
        }
        quarry=g.id;
    }
    dest=g;
    return route(m,g,api);
}
// Project the enemy's next firing positions as well as the present one.
function ambush(s,api,foes){
    let m=s.me,ls=[];
    if(m.shield>1.2)return ls;
    for(let e of foes){
        let real=e.weapon==='laser'&&e.ammo>0;
        if(!real&&!s.items.some(p=>p.type==='laser'&&dist(p,e)<158&&dist(p,m)>dist(p,e)+36&&(dist(p,e)<78||travel(e,p)<165)))continue;
        let x=e.x,y=e.y,px=x,py=y,dx=.1*e.vx,dy=.1*e.vy;
        for(let j=0;j<4;j++){
            if(dx&&api.clear(x,y,x+dx,y,14.1))x+=dx;
            if(dy&&api.clear(x,y,x,y+dy,14.1))y+=dy;
            if(j===0){px=x;py=y}
        }
        ls.push({x:e.x,y:e.y,px,py,fx:x,fy:y,d:dist(m,e),a:e.angle});
    }
    return ls;
}
// One-bounce visibility via the virtual image of the shooter in a wall.
// A clear path must reach the solid part of the face on both legs.
let faces=null;
function makeFaces(s){
    faces=[[],[]];
    for(let i=0;i<2;i++)for(let j=0;j<=(i?NR:NC);j++)faces[i].push([]);
    for(let w of s.walls){
        let h=w[0]===w[2]?0:1;
        let a=w[1-h],b=w[3-h],k=Math.round(w[h]/U),c=faces[h][k];
        if(c)c.push(Math.min(a,b)-6.2,Math.max(a,b)+6.2);
    }
}
function mirrors(s,e,m){
    if(!faces)makeFaces(s);
    let r=[];
    for(let h=0;h<2;h++){
        let src=h?e.y:e.x,tar=h?m.y:m.x,start=h?e.x:e.y,end=h?m.x:m.y;
        let k0=Math.round(src/U),d=abs(tar-src);
        for(let z=-5;z<=5;z++){
            let k=k0+z,w=faces[h][k];
            if(!w||!w.length)continue;
            let pos=k*U+(src<k*U?-6.2:6.2),dx=pos-src;
            if((pos-tar)*Math.sign(dx)<-75 || abs(dx)>d+196 || abs(pos-tar)>d+196)continue;
            let dist1=abs(dx)+abs(pos-tar),y=start+abs(dx)*(end-start)/(dist1+.01);
            let ok=false;
            for(let j=0;j<w.length;j+=2)if(y>=w[j]-100&&y<=w[j+1]+100){ok=true;break}
            if(!ok)continue;
            let t=abs(wrap((h?at(dx,y-start):at(y-start,dx))-e.a));
            r.push({h,src,start,w,pos,dx,k:dist1+t*100});
        }
    }
    r.sort((a,b)=>a.k-b.k);
    if(r.length>9)r.length=9;
    return r;
}
function rayHit(path,t,r=16.8,minD=0){
    for(let j=1;j<path.length;j++){
        let a=path[j-1],b=path[j],u=b.x-a.x,v=b.y-a.y,x=t.x-a.x,y=t.y-a.y;
        if(b.d<minD)continue;
        let k=cap(0,(u*x+v*y)/(u*u+v*v+.000001),1);
        if(sq(x-u*k)+sq(y-v*k)<r*r)return a.d+k*(b.d-a.d);
    }
    return 1e5;
}
// 激光在命令内第一次转到给定角度时发射，选角也就是选发射帧。
// 枚举静止、前进、倒车时的发射点，发射点的移动可让射线绕过墙角。
let lastBeam=null;
function laser(s,api,foes){
    let m=s.me,delay=Math.max(1,Math.ceil(m.cooldown*60-.001));
    if(!m.ammo||delay>21)return null;
    const allies=s.tanks.filter(e=>e.alive&&e.id!==m.id&&e.team===m.team);
    let best=null,top=-1e5,queue=[],collect=true;
    let busy=s.bullets.length>=9,duel=foes.length===1,close=dist(m,foes[0])<725;
    const targets=foes.filter(e=>dist(m,e)<1180);
    function ray(a,speed=0){
        a=Math.round(wrap(a)*10000)*.0001;
        let da=wrap(a-m.angle),frames=Math.max(delay,Math.ceil(abs(da)/.064-.00001));
        let now=frames<=6,lag=frames/60,t=Math.min(.115,lag*.48);
        let x=m.x,y=m.y;
        if(speed){
            if(!now)return;
            let f=m.angle;
            for(let j=0;j<frames;j++){
                f+=cap(-.064,wrap(a-f),.064);
                x+=1.8*speed*C(f);y+=1.8*speed*S(f);
            }
            if(!api.clear(m.x,m.y,x,y,14.48))return;
            if(foes.length&&sq(x-foes[0].x)+sq(y-foes[0].y)<sq(29+108*lag))return;
            if(s.items.some(p=>p.type==='spread'&&sq(p.x-x)+sq(p.y-y)<625))return;
        }
        let path=api.trace(x,y,a,s.rules.laserRange,3);
        for(let j=1;j<path.length;j++){
            let l=path[j-1],r=path[j],len=r.d-l.d;
            if(len<.001)continue;
            let u=(r.x-l.x)/len,v=(r.y-l.y)/len;
            let who=null,first=1e5,err=0,staticErr=0;
            for(let k=0;k<targets.length;k++){
                let e=targets[k],sx=e.x-l.x,sy=e.y-l.y;
                let dx=sx+e.vx*t,dy=sy+e.vy*t,q=dx*u+dy*v;
                if(q< -18||q>len+18)continue;
                let z=cap(0,q,len),off=dy*u-dx*v,d2=sq(dx-u*z)+sq(dy-v*z);
                if(collect&&!speed&&j>1&&l.d+z>75&&d2<2304&&d2>6&&queue.length<32){
                    let b=wrap(a+at(j%2?off:-off,l.d+z));
                    queue.push({a:b,rank:abs(wrap(b-m.angle))+.0002*d2});
                }
                if(d2>302.76)continue;
                let p=q-sqrt(Math.max(0,302.76-off*off));
                if(p>=first)continue;
                let zz=cap(0,sx*u+sy*v,len);
                staticErr=sqrt(sq(sx-zz*u)+sq(sy-zz*v));
                err=sqrt(d2);first=p;who=e;
            }
            if(!who)continue;
            if(err>15.55)return;
            if(!duel&&who.weapon!=='laser'&&s.idle<52&&dist(m,who)>115)return;
            let shield=who.shield>lag+.01,enemyGun=who.weapon==='laser'&&who.ammo;
            if(shield&&who.shield>lag+.07&&s.remaining>10)return;
            let reliable=staticErr+108*lag<17.2;
            let score=(now?1400:0)+(enemyGun?180:0)-(shield?365:0)
                   -frames*(now?(enemyGun?31:15):6)-err*5-staticErr*2-(j-1)*9-(l.d+first)*.022
                   -(speed?8:0)+(reliable?22:0);
            if(score<=top)return;
            if(now){
                let stop=reliable?j:path.length-1;
                for(let k=1;k<=stop;k++){
                    let l0=path[k-1],r0=path[k],u0=r0.x-l0.x,v0=r0.y-l0.y,den=u0*u0+v0*v0+.00001;
                    for(let n=k===1?0:-1;n<allies.length;n++){
                        let h=n<0?null:allies[n],dx=(h?h.x:x)-l0.x,dy=(h?h.y:y)-l0.y;
                        let q=cap(0,(dx*u0+dy*v0)/den,1);
                        if(sq(dx-u0*q)+sq(dy-v0*q)<sq(h?29:18.1))return;
                    }
                }
            }
            top=score;best={a,fire:now,ls:true,lock:now,speed,b:now?(shield?630:(duel&&reliable?15700:2750)):shield?44:152};
            return;
        }
    }
    if(lastBeam!==null)ray(lastBeam);
    for(let e of targets){
        let a=dir(m,e),d=dist(m,e),t=cap(.017,abs(wrap(a-m.angle))/3.84,.1);
        ray(a);ray(at(e.y-m.y+e.vy*t*.6,e.x-m.x+e.vx*t*.6));
        if(d>20)ray(a+cap(-.45,wrap(m.angle-a),.45)*Math.min(1,19/d));
    }
    if(top<1410&&targets.length){
        let n=busy?10:18;
        for(let i=0;i<=2*n;i++)ray(m.angle+(i%2?1:-1)*Math.ceil(i/2)*.3836/n);
    }
    if(top<850&&delay<=6&&!busy&&close&&foes.length<3){
        for(let j=0;j<18;j++){
            let a=m.angle+(j%2?1:-1)*(Math.floor(j/2)+.55)*.044;
            ray(a,1);ray(a,-1);
        }
    }
    if(top<850&&targets.length){
        let count=busy?22:40;
        for(let j=0;j<count;j++)ray(m.angle+.384+(j+s.tick*.381966%1)*(TAU-.768)/count);
    }
    if(top<1370&&queue.length&&!busy){
        collect=false;queue.sort((a,b)=>a.rank-b.rank);
        let prev=-10;
        for(let j=0;j<queue.length&&j<11;j++){
            let f=queue[j].a;
            if(abs(f-prev)>.0008)ray(f);
            prev=f;
        }
    }
    lastBeam=best?best.a:null;
    return best;
}
function predict(m,e,api,delay){
    let x=e.x,y=e.y,d=dist(m,e),t=delay+d/140;
    if(abs(e.vx)+abs(e.vy)<2)return e;
    // Iterate the time of flight, shrinking the lead on uncertain long shots.
    for(let i=0;i<4;i++){
        let k=Math.min(t,.76);
        x=e.x+k*e.vx;y=e.y+k*e.vy;
        t=delay+sqrt(sq(m.x-x)+sq(m.y-y))/140;
    }
    if(api.clear(e.x,e.y,x,y,14.3))return {x,y};
    let dx=(x-e.x)/5,dy=(y-e.y)/5;
    x=e.x;y=e.y;
    for(let i=0;i<5;i++){
        if(dx&&api.clear(x,y,x+dx,y,14.2))x+=dx;
        if(dy&&api.clear(x,y,x,y+dy,14.2))y+=dy;
    }
    return {x,y};
}
function bankAim(s,api,m,p,maxLen){
    let planes=mirrors(s,{x:m.x,y:m.y,a:m.angle},p),best=null,top=1e9;
    for(let b of planes){
        let end=b.h?p.x:p.y,dy=b.pos-(b.h?p.y:p.x);
        if(dy*b.dx<=0)continue;
        let len=sqrt(sq(b.dx+dy)+sq(end-b.start));
        if(len>maxLen)continue;
        let u=b.start+(end-b.start)*b.dx/(b.dx+dy),w=b.w,ok=false;
        for(let j=0;j<w.length;j+=2)if(u>w[j]+1&&u<w[j+1]-1){ok=true;break}
        if(!ok)continue;
        let x=b.h?u:b.pos,y=b.h?b.pos:u;
        let a=at(y-m.y,x-m.x),q=len+abs(wrap(a-m.angle))*75;
        if(q>=top||!api.clear(m.x,m.y,x,y,2.99)||!api.clear(p.x,p.y,x,y,2.99))continue;
        if(rayHit(api.trace(m.x,m.y,a,len+10,2),p,14)>len+11)continue;
        top=q;best={a,len};
    }
    return best;
}
function aim(s,api,foes){
    let m=s.me,sp=m.weapon==='spread',a=null,best=-1e5,lock=false;
    if(m.weapon==='laser'){
        if(foes.length>1&&s.idle<52&&!foes.some(e=>e.weapon==='laser'||dist(m,e)<135))return null;
        return laser(s,api,foes);
    }
    if(m.cooldown>.34||m.ammo<(sp?3:1))return null;
    if(s.items.some(p=>p.type!=='shield'&&dist(p,m)<36))return null;
    for(let e of foes){
        let d=dist(m,e),f=dir(m,e),turn=abs(wrap(f-m.angle));
        if(d>300 || (d>125&&m.ammo<3) || (d>175&&foes.length>1))continue;
        let p=predict(m,e,api,Math.min(.15,Math.max(turn/3.84,m.cooldown,.017)));
        let bank=false;
        if(api.clear(m.x,m.y,p.x,p.y,3))f=dir(m,p);
        else if(!api.clear(m.x,m.y,e.x,e.y,3)){
            if(d>285||e!==foes[0]||m.cooldown>.18||m.ammo<2)continue;
            let t=bankAim(s,api,m,p,385);
            if(!t)continue;
            f=t.a;d=t.len;bank=true;
        }
        turn=abs(wrap(f-m.angle));
        let val=71-d*.135-turn*12-(bank?13:0)+(d<100?35:0)+(d<64?64:0);
        if(val>best){a=f;best=val;lock=bank}
    }
    if(a===null||best<4)return null;
    let fire=m.cooldown<=.101 && abs(wrap(a-m.angle))<=.384;
    if(fire){
        for(let k=sp?-1:0;k<=(sp?1:0);k++){
            let p=api.trace(m.x,m.y,a+k*.19,500,7);
            if(p.length>=3&&rayHit(p,m,23,p[1].d+.01)<138)return null;
            for(let e of s.tanks)if(e.alive&&e.team===m.team&&e.id!==m.id&&rayHit(p,e,25)<1000)return null;
        }
    }
    return {a,fire,ls:false,b:fire?best:best*.58,lock:fire&&lock};
}
// 每 3 个物理帧采一个样本，沿累计路程插值。仅略过自己尚未反弹的炮弹。
function threats(s,api,N){
    let out=[],m=s.me;
    for(let b of s.bullets){
        let d=dist(m,b);
        if(d>25+248*N*.05)continue;
        let p=api.trace(b.x,b.y,at(b.vy,b.vx),Math.min(b.life*140,N*7+1),Math.max(0,10-b.bounces));
        if(p.length<2)continue;
        let j=1;
        for(let i=1;i<=N;i++){
            let l=i*7;
            while(j<p.length&&p[j].d<l-.01)j++;
            if(j===p.length)break;
            if(j===1&&b.owner===m.id&&!b.bounces)continue;
            let a=p[j-1],c=p[j],k=(l-a.d)/(c.d-a.d+.00001);
            let x=a.x+(c.x-a.x)*k,y=a.y+(c.y-a.y)*k;
            if(sq(x-m.x)+sq(y-m.y)>sq(i*5.4+40))continue;
            (out[i]||(out[i]=[])).push(x,y);
        }
    }
    return out;
}
function localWalls(s,m,R){
    return walls.filter(w=>m.x+R>w[0]&&m.y+R>w[1]&&m.x-R<w[2]&&m.y-R<w[3]);
}
function closeThreat(s,api,foes){
    let m=s.me;
    if(m.shield>1||m.weapon==='laser')return null;
    for(let e of foes){
        let d=dist(m,e);
        if(d>174)break;
        if(e.ammo<(e.weapon==='spread'?3:1)||e.weapon==='laser'||!api.clear(m.x,m.y,e.x,e.y,3))continue;
        return {x:e.x,y:e.y,a:e.angle,d,ready:e.cooldown,spread:e.weapon==='spread' ? 0.19:0};
    }
    return null;
}
function pointBlank(x,y,i,e){
    let d=sqrt(sq(x-e.x)+sq(y-e.y));
    if(d>=150)return 0;
    let t=i*.05,da=abs(wrap(at(y-e.y,x-e.x)-e.a));
    let dt=Math.max(t-(d-16)/140,0);
    let flex=.12+3.84*Math.min(dt,.4)+e.spread;
    let aim=cap(0,1.5-((da-flex)*d)/32,1);
    let risk=(150-d)*.07+Math.max(0,95-d)*.38;
    if(dt+.1>=e.ready && dt>0)risk+=aim*Math.max(0,135-d)*.65;
    else if(t+.1>=e.ready)risk+=aim*Math.max(0,125-d)*.16;
    return risk;
}
// 避弹时不同的第一步必须允许有不同的退路，不能假定油门和炮口一秒不变。
// 每拍重算，节点只保留相隔一定位置或朝向的候选。按三帧积分。
let byCell=null;
function indexWalls(){
    byCell=Array.from({length:total},()=>[]);
    for(let w of walls){
        let l=cap(0,Math.floor(w[0]/U),NC-1),r=cap(0,Math.floor(w[2]/U),NC-1);
        for(let j=Math.max(0,Math.floor(w[1]/U));j<=Math.min(NR-1,Math.floor(w[3]/U));j++)
            for(let k=l;k<=r;k++)byCell[NC*j+k].push(w);
    }
}
function branch(s,api,foes,g,gun,bs){
    if(!byCell)indexWalls();
    let m=s.me,life=s.remaining;
    let mob=s.tanks.filter(e=>e.id!==m.id&&e.alive&&dist(e,m)<153);
    let enemy=foes[0],range=dist(m,enemy),bearing=dir(m,enemy);
    let visible=range<225&&api.clear(m.x,m.y,enemy.x,enemy.y,3);
    let hot=visible&&enemy.cooldown<.26&&enemy.ammo>0&&m.shield<.45;
    let ax=C(enemy.angle),ay=S(enemy.angle),face=gun?gun.a:bearing;
    let rush=pressure>.5;
    let guide=dir(m,g),gd=dist(m,g),count=s.bullets.length;
    let width=count>=10?3:count>=6?4:5;
    let horizon=Math.min(Math.max(4,Math.ceil(life*20)),count>11?14:bs.length?20:10);
    function expand(n,a,v,i0,end,cmd){
        let x=n.x,y=n.y,h=n.h,score=n.score,hit=n.hit,dead=0;
        let dGoal=sqrt(sq(x-g.x)+sq(y-g.y));
        let gap=999,near=0;
        for(let i=i0;i<=end;i++){
            let turn=cap(-.192,wrap(a-h),.192);
            h=wrap(h+turn);
            if(v){
                let k=h-turn/3,dx=5.4*v*C(k),dy=5.4*v*S(k),xx=x+dx,yy=y+dy;
                let bw=byCell[cell(xx,yy)];
                for(let j=0;j<bw.length;j++){
                    let w=bw[j];
                    if(xx>w[0]&&xx<w[2]&&yy>w[1]&&yy<w[3]){
                        if(x<=w[0]+.0001)xx=w[0];else if(x>=w[2]-.0001)xx=w[2];
                        else if(y<=w[1]+.0001)yy=w[1];else if(y>=w[3]-.0001)yy=w[3];
                    }
                }
                for(let j=0;j<mob.length;j++){
                    let e=mob[j];
                    if(sq(xx-e.x)+sq(yy-e.y)<829.4){xx=x;yy=y;break}
                }
                x=xx;y=yy;
            }
            let b=bs[i];
            if(b)for(let j=0;j<b.length;j+=2){
                let d2=sq(x-b[j])+sq(y-b[j+1]);
                if(d2>900)continue;
                let d=sqrt(d2);
                if(d<18.36){
                    if(m.shield>i*.05&&(hit<0||i-hit<3)){
                        if(hit<0){score-=124;hit=i}
                    }else{dead=1;score-=90000-i*2600;break}
                }else gap=Math.min(gap,d);
            }
            if(dead)break;
            if(hot&&i<9){
                let x1=x-enemy.x,y1=y-enemy.y,z=x1*ax+y1*ay,side=abs(x1*ay-y1*ax);
                if(z>0&&z<120)near=Math.max(near,(120-z)*cap(0,(40-side)*.038,1));
            }
        }
        if(!dead){
            let p=sqrt(sq(x-g.x)+sq(y-g.y));
            let w=i0===1?1:i0===3?.52:.22;
            score+=(dGoal-p)*w*(rush?2.45:1.13);
            if(gap<29)score-=sq(29-gap)*(gap<21?1.36:.34)*Math.max(.24,1-i0*.04);
            score-=near*w*(rush?.32:1.18);
            if(i0===1){
                if(cmd.fire)score+=gun.ls?2600:Math.min(66,gun.b);
                else if(gun)score-=abs(wrap(h-face))*(gun.ls?160:25);
                else if(visible)score-=abs(wrap(h-face))*13;
                if(gd>9){
                    let theta=abs(wrap(h-guide));score-=Math.min(theta,PI-theta)*(rush?17:4);
                }
                if(v*oldMove<0)score-=1.8;
            }
        }
        return {x,y,h,score,hit,dead,cmd};
    }
    let root={x:m.x,y:m.y,h:m.angle,score:0,hit:-1};
    let pool=[];
    function launch(a,v,fire=false){
        a=wrap(a);
        let cmd={angle:a,move:v,fire};
        pool.push(expand(root,a,v,1,2,cmd));
    }
    launch(guide,1);launch(guide+PI,-1);launch(face,gun&&gun.speed||0,!!(gun&&gun.fire));
    if(gun&&!gun.lock){launch(face,1,gun.fire);launch(face,-1,gun.fire)}
    launch(m.angle,0);launch(guide,0);
    if(gd<20){
        let u=cap(.01,gd/10.8,1);
        launch(guide,u);launch(guide+PI,-u);
    }
    for(let i=-1;i<=1;i++)for(let v of [1,-1])launch(m.angle+i*1.3,v);
    function order(a,b){return b.score-a.score}
    let stopped=null;
    for(let start=3;start<=horizon;start+=4){
        pool.sort(order);
        let keep=[],next=[];
        for(let i=0;i<pool.length&&keep.length<width;i++){
            let p=pool[i],ok=true;
            if(p.dead){if(!stopped||p.score>stopped.score)stopped=p;break}
            for(let q of keep)if(sq(p.x-q.x)+sq(p.y-q.y)<54&&abs(wrap(p.h-q.h))<.41){ok=false;break}
            if(ok)keep.push(p);
        }
        if(!keep.length)break;
        let end=Math.min(horizon,start+3);
        for(let p of keep){
            next.push(expand(p,p.h,0,start,end,p.cmd));
            for(let i=-1;i<=1;i++){
                let a=wrap(p.h+i*1.05);
                next.push(expand(p,a,1,start,end,p.cmd));
                next.push(expand(p,a,-1,start,end,p.cmd));
            }
        }
        pool=next;
    }
    pool.sort(order);
    if(stopped&&stopped.score>pool[0].score)return stopped.cmd;
    return pool[0].cmd;
}
// 预估敌方本拍与下两拍能瞄到的反射扇面，筛出靠近本车的线段。
function hazardRays(s,api,guns){
    let out=[],m=s.me;
    for(let e of guns){
        if(e.d>1150)continue;
        const n=guns.length>1||s.bullets.length>7?21:39;
        for(let i=0;i<n;i++){
            let z=(i+1)>>1,off=(i%2?1:-1)*(z<12?z*.034:.39+.091*(z-12));
            let line=api.trace(e.x,e.y,e.a+off,s.rules.laserRange,3);
            for(let j=2;j<line.length;j++){
                let a=line[j-1],b=line[j],x=m.x-a.x,y=m.y-a.y;
                let u=b.x-a.x,v=b.y-a.y,f=1/(u*u+v*v+.0001),t=cap(0,(u*x+v*y)*f,1);
                if(sq(x-t*u)+sq(y-t*v)>5625)continue;
                out.push({x:a.x,y:a.y,u,v,f,w:abs(off)<.39?1:.54});
                if(out.length===18)return out;
            }
        }
    }
    return out;
}
function exposed(rays,x,y){
    let risk=0;
    for(let j=0;j<rays.length;j++){
        let p=rays[j],dx=x-p.x,dy=y-p.y,h=cap(0,(dx*p.u+dy*p.v)*p.f,1);
        let r=sq(dx-p.u*h)+sq(dy-p.v*h);
        if(r<1600)risk=Math.max(risk,(r<361?460-r*.54:(40-sqrt(r))*11)*p.w);
    }
    return risk;
}
// 用实际位移区分短暂瞄准和原地僵住。沿路标确实没有进展时才改变路径。
let anchor=null,fixedAt=0,deviate=null,until=0;
function unstick(s,api,g,foes,guns){
    let m=s.me;
    if(!anchor||dist(m,anchor)>25){anchor={x:m.x,y:m.y};fixedAt=s.tick}
    if(s.tick<until&&deviate&&dist(m,deviate)>8)return route(m,deviate,api);
    if(foes.length>1||s.idle<26||s.tick-fixedAt<32||dist(m,g)<3||guns.length&&s.idle<75)return g;
    let goal=dest,src=cell(m.x,m.y),best=-1e6;
    for(let k of adj[src]){
        let c=cells[k],v=-dist(c,goal)-Math.max(0,72-dist(g,c))*1.55;
        for(let p of s.items)if(p.type==='spread'&&m.weapon==='laser'&&dist(c,p)<50)v-=440;
        v+=33*adj[k].length;
        if(v>best){best=v;deviate=c}
    }
    until=s.tick+12;fixedAt=s.tick;
    return route(m,deviate,api);
}
function decide(s,api){
    if(!walls)prep(s);
    const m=s.me,foes=s.tanks.filter(e=>e.alive&&e.team!==m.team).sort((a,b)=>dist(a,m)-dist(b,m));
    if(!foes.length)return {angle:m.angle,move:0,fire:false};
    const guns=ambush(s,api,foes),g=unstick(s,api,chooseGoal(s,api,foes,guns),foes,guns),gun=aim(s,api,foes);
    const near=closeThreat(s,api,foes),dg=dist(m,g),nt=cap(3,Math.round(dg/5.4),14);
    const bs=threats(s,api,22),N=Math.max(nt,bs.length-1,near?18:guns.length?14:6);
    const ws=localWalls(s,m,N*5.4+1);
    const other=s.tanks.filter(e=>e.alive&&e.id!==m.id&&dist(m,e)<150);
    const avoid=m.weapon==='laser'?s.items.find(t=>t.type==='spread'&&dist(m,t)<96):null;
    const beams=hazardRays(s,api,guns);
    let axis=dir(m,foes.find(e=>e.weapon==='laser')||foes[0]);
    let best=-1e12,res,bestRisk=0;
    // 一次只执行前 0.1 秒。余下的轨迹用于比较过墙、刹车、倒车和开火的后果。
    function test(a,v,shot,change=0){
        let initial=v;
        let x=m.x,y=m.y,f=m.angle,sc=0,danger=0,prog=0;
        if(shot)sc+=gun.b*(gun.fire?1:1-pressure*.45);
        if(v&&v===oldMove&&abs(wrap(a-oldAngle))<.25)sc+=1.6;
        if(v*oldMove<0)sc-=2.6;
        if(s.tick<until&&dg>8&&!v)sc-=22;
        if(dg>8&&foes.length===1&&s.idle>52&&!v&&!shot)sc-=7;
        if(m.weapon==='laser'&&!shot)sc+=(guns.length?18:9)*C(a-axis);
        for(let i=1;i<=N;i++){
            if(change===3 && i===3)v=0;
            else if(change && i===5)v=change===1?0:-v;
            let turn=cap(-.192,wrap(a-f),.192);f=wrap(f+turn);
            if(i===2&&!shot&&dg>15){
                let delta=abs(wrap(f-guide));
                sc-=4.5*Math.min(delta,abs(PI-delta));
            }
            if(v){
                let nx=x+5.4*v*C(f-turn/3),ny=y+5.4*v*S(f-turn/3);
                for(let z=0;z<ws.length;z++){
                    let w=ws[z];
                    if(nx>w[0]&&nx<w[2]&&ny>w[1]&&ny<w[3]){
                        if(x<=w[0]+.001)nx=w[0];
                        else if(x>=w[2]-.001)nx=w[2];
                        else if(y<=w[1]+.001)ny=w[1];
                        else if(y>=w[3]-.001)ny=w[3];
                    }
                }
                for(let k=0;k<other.length;k++){
                    let e=other[k];if(sq(nx-e.x)+sq(ny-e.y)<829){nx=x;ny=y;break}
                }
                x=nx;y=ny;
            }
            if(near&&(i===4||i===9||i===15))sc-=pointBlank(x,y,i,near)*(1-pressure*(foes.length>1?.43:.7));
            if(guns.length&&(i===2||i===7||i===14)){
                if(beams.length)sc-=exposed(beams,x,y)*(i===2?1:i===7?.62:.16)*(1-.7*pressure);
                for(let e of guns){
                    let d=sqrt(sq(x-e.x)+sq(y-e.y));
                    let weight=1-.76*pressure;
                    if(e.d<995)sc+=weight*(d-e.d)*(i===7 ? 0.53:.22);
                    if(d<1015){
                        let los=api.clear(x,y,e.x,e.y,2);
                        let px=i===2?e.px:e.fx,py=i===2?e.py:e.fy;
                        if(!los&&(px!==e.x||py!==e.y))los=api.clear(x,y,px,py,1.8);
                        if(los)sc-=weight*(i===2?335:i===7?230:105)*(1.35+Math.max(0,1-abs(wrap(at(y-e.y,x-e.x)-e.a))));
                    }
                }
            }
            if(avoid&&s.remaining>32&&sq(x-avoid.x)+sq(y-avoid.y)<630)sc-=60;
            let bb=bs[i];
            if(bb)for(let j=0;j<bb.length;j+=2){
                let d2=sq(x-bb[j])+sq(y-bb[j+1]);
                if(d2<1444){
                    let d=sqrt(d2),risk=(d<18.7?12000:0)+sq(Math.max(0,33-d))*(d<23?1.6:.25);
                    danger=Math.max(danger,risk*(1-i*.037)*(m.shield>i*.05 ? 0.095:1));
                }
            }
            if(i===2||i===nt||i===6){
                let d=sqrt(sq(x-g.x)+sq(y-g.y));
                prog+=(1+pressure*2)*(dg-d)*(i===2 ? 0.45:i===nt ? 0.7:.26);
            }
        }
        sc+=prog-danger-(change&&change!==3?9:0);
        if(sc>best){best=sc;bestRisk=danger;res={angle:a,move:initial,fire:!!(shot&&gun.fire)}}
    }
    let f=dir(m,g),guide=f;
    test(f,1,false);test(wrap(f+PI),-1,false);
    if(dg<38){let v=cap(.1,dg/25,.8);test(f,v,false);test(wrap(f+PI),-v,false)}
    if(dg>12)test(abs(wrap(f-m.angle))<1.57?f:wrap(f+PI),0,false);
    if(gun){if(!gun.lock){test(gun.a,1,true);test(gun.a,-1,true)}test(gun.a,gun.speed||0,true)}
    if(m.weapon==='laser')test(axis,0,false);
    test(m.angle,0,false);
    for(let j=0;j<12;j++)test(wrap(m.angle+(j-6)*.524),j<3||j>9?-1:1,false);
    if(bestRisk>75 && guns.length<2 && s.bullets.length<=9 && ws.length<22){
        for(let j=-1;j<=1;j++){
            let u=wrap(m.angle+j*.98);
            for(let v=-1;v<=1;v+=2){test(u,v,false,1);test(u,v,false,2)}
        }
    }
    // 常规轨迹即将撞弹时，放宽后续转向和刹车，不强制整段沿一个方向行驶。
    if(bestRisk>72 && bs.length>1 && !guns.length && !res.fire && s.bullets.length<15){
        let escape=branch(s,api,foes,g,gun,bs);
        if(escape&&Number.isFinite(escape.angle)&&Number.isFinite(escape.move))res=escape;
    }
    if(!res||!Number.isFinite(res.angle)||!Number.isFinite(res.move))return {angle:m.angle,move:0,fire:false};
    oldAngle=res.angle;oldMove=res.move;
    return res;
}
