// Fable | 弹道擂台 03
// 只保留本局的地图、路径缓存和上一拍的意图。所有预测均以决策时刻为起点。
const PI=Math.PI, TAU=2*PI, C=Math.cos, S=Math.sin, at=Math.atan2, abs=Math.abs, sqrt=Math.sqrt;
function wrap(a){return a>PI?a-TAU:a< -PI?a+TAU:a}
function cap(a,x,b){return x<a?a:x>b?b:x}
function sq(x){return x*x}
function dist(a,b){return sqrt(sq(a.x-b.x)+sq(a.y-b.y))}
function dir(a,b){return at(b.y-a.y,b.x-a.x)}
const center={x:640,y:320};
let walls, dest, oldMove=0,oldAngle=0, adj, cells, hubs,fromId=-1,par,steps;
function cell(x,y){return cap(0,Math.floor(x/64),19)+20*cap(0,Math.floor(y/64),9)}
// 膨胀墙体供短程走位模拟，同时构建格子连通图和可站立的圈心候选点。
function prep(s){
    walls=[];adj=[];cells=[];hubs=[];
    let vert=new Uint8Array(220),horz=new Uint8Array(220);
    for(let w of s.walls){
        let x=Math.min(w[0],w[2]),y=Math.min(w[1],w[3]),u=Math.max(w[0],w[2]),v=Math.max(w[1],w[3]);
        walls.push([x-17.6,y-17.6,u+17.6,v+17.6]);
        if(x===u){for(let i=y;i<v;i+=64)vert[Math.round(i/64)*20+Math.round(x/64)]=1}
        else for(let i=x;i<u;i+=64)horz[Math.round(y/64)*20+Math.round(i/64)]=1;
    }
    for(let i=0;i<200;i++){
        let a=[];adj.push(a);
        if(i%20>0&&!vert[i])a.push(i-1);
        if(i%20<19&&!vert[i+1])a.push(i+1);
        if(i>=20&&!horz[i])a.push(i-20);
        if(i<180&&!horz[i+20])a.push(i+20);
        let p={x:i%20*64+32,y:Math.floor(i/20)*64+32,id:i};
        cells.push(p);
        if(dist(p,center)<50){
            let sx=Math.sign(p.x-640),sy=Math.sign(p.y-320);
            for(let j=0;j<4;j++){
                let x=640+sx*((j&1)?17.75:.05),y=320+sy*((j&2)?17.75:.05);
                if(walls.some(w=>x>w[0]&&y>w[1]&&x<w[2]&&y<w[3]))continue;
                hubs.push({x,y,id:i,r:dist({x,y},center)});break;
            }
        }
    }
    steps=new Int16Array(200);par=new Int16Array(200);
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
    let radius=pressure>0?14.15:14.4;
    if(api.clear(m.x,m.y,p.x,p.y,radius))return p;
    let k=cell(p.x,p.y);
    if(steps[k]>=999)return cells[fromId];
    while(steps[k]>5)k=par[k];
    while(k!==fromId){
        let c=cells[k];
        if(api.clear(m.x,m.y,c.x,c.y,radius))return c;
        if(pressure>0&&steps[k]===1)return {x:(cells[fromId].x+c.x)/2,y:(cells[fromId].y+c.y)/2};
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
        d=lootMaps[src]=new Int16Array(200);d.fill(500);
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
let bunker=null,safeTick=-20,pressure=0;
function chooseGoal(s,api,foes,guns){
    let m=s.me,left=s.remaining,home=null,hc=1e8;
    bfs(cell(m.x,m.y));
    for(let p of hubs){
        let z=cost(m,p)+p.r*(left<12?5:2);
        if(z<hc){home=p;hc=z}
    }
    if(!home)home=center;
    let g=home,best=0,dc=cost(m,home);
    pressure=cap(0,(9+dc/63-left)*.25,1);
    if(left>7+dc/70){
        for(let p of s.items){
            let d=travel(m,p),v=p.type==='shield'?(m.shield>3?160:830):p.type==='laser'?(m.weapon==='laser'?120:990):(m.weapon==='normal'?190:0);
            if(!v || left<5+(d+dist(p,center))/68)continue;
            if(dest && dist(dest,p)<1)v+=70;
            v-=d+.22*(dist(p,center)-dc);
            let rival=1e6;
            for(let e of foes)rival=Math.min(rival,travel(e,p));
            if(rival+12<d){
                v-=220+Math.min(375,1.9*(d-rival));
                if(p.type==='laser'&&rival<260&&rival+20<d && m.shield<2)v-=700;
            }
            if(d<85 && d<=rival+10)v+=200;
            for(let e of guns)if(dist(e,p)<Math.min(470,e.d+30))v-=p.type==='shield'&&d<240?60:500;
            if(v>best){best=v;g=p}
        }
        if(g===home && guns.length && left>10+dc/70){
            if(!bunker || s.tick-safeTick>=9){
                let bv=-1e9;safeTick=s.tick;
                for(let i=0;i<200;i++){
                    let c=cells[i],d=steps[i]*56;
                    if(d>430||d+dist(c,center)>(left-10)*67)continue;
                    let de=900;
                    for(let e of guns)de=Math.min(de,dist(c,e));
                    let v=Math.min(680,de)*1.35-.5*d-dist(c,center)*.3+(adj[i].length===2?35:adj[i].length===1?-65:0);
                    if(v>bv){bv=v;bunker=c}
                }
            }
            if(bunker)g=bunker;
        }else{
            safeTick=-20;
            if(g===home && foes.length && left>15 && (m.weapon==='laser'||m.shield>2) && dist(m,foes[0])>140)g=foes[0];
        }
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
        if(!real&&!s.items.some(p=>p.type==='laser'&&dist(p,e)<86&&dist(p,m)>dist(p,e)+5))continue;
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
    for(let i=0;i<2;i++)for(let j=0;j<=(i?10:20);j++)faces[i].push([]);
    for(let w of s.walls){
        let h=w[0]===w[2]?0:1;
        let a=w[1-h],b=w[3-h],k=Math.round(w[h]/64),c=faces[h][k];
        if(c)c.push(Math.min(a,b)-6.2,Math.max(a,b)+6.2);
    }
}
function mirrors(s,e,m){
    if(!faces)makeFaces(s);
    let r=[];
    for(let h=0;h<2;h++){
        let src=h?e.y:e.x,tar=h?m.y:m.x,start=h?e.x:e.y,end=h?m.x:m.y;
        let k0=Math.round(src/64),d=abs(tar-src);
        for(let z=-5;z<=5;z++){
            let k=k0+z,w=faces[h][k];
            if(!w||!w.length)continue;
            let pos=k*64+(src<k*64?-6.2:6.2),dx=pos-src;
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
// Test every beam in travel order. Fire from rest so a late-frame turn
// never shifts the origin of a bank shot.
function laser(s,api,foes){
    let m=s.me;if(m.ammo<1||m.cooldown>.45)return null;
    let victims=s.tanks.filter(e=>e.alive&&e.id!==m.id);
    let best=null,top=-1e6;
    function probe(f){
        f=Math.round(wrap(f)*10000)/10000;
        let turn=abs(wrap(f-m.angle)),frames=Math.max(1,Math.ceil(turn/.064-.00001),Math.ceil(m.cooldown*60-.001));
        let t=Math.min(.145,frames/60);
        let path=api.trace(m.x,m.y,f,1152,3);
        for(let j=1;j<path.length;j++){
            let a=path[j-1],b=path[j],u=b.x-a.x,v=b.y-a.y,den=u*u+v*v+.000001;
            let shield=false,who=null,near=1e9,err=0,unsafe=false;
            for(let i=(j===1?0:-1);i<victims.length;i++){
                let e=i<0?m:victims[i];
                let x=e.x-a.x,y=e.y-a.y,h=cap(0,(u*x+v*y)/den,1);
                let r=sq(x-u*h)+sq(y-v*h);
                if(e.team===m.team){
                    if(r<sq(i<0?19:28))unsafe=true;
                    continue;
                }
                if(r>sq(18+108*t))continue;
                let dx=x+e.vx*t,dy=y+e.vy*t,k=cap(0,(u*dx+v*dy)/den,1);
                let miss=sqrt(sq(dx-u*k)+sq(dy-v*k));
                if(miss<15.6 && k<near){who=e;near=k;err=miss*.68+sqrt(r)*.32}
            }
            if(unsafe)return;
            if(who){
                shield=who.shield>t;
                let now=frames<=6;
                let score=(now?600:0)-frames*8-(j-1)*14-err*2.4-(shield?170:0)+(who.weapon==='laser'?105:0)-a.d*.016;
                if(score>top){
                    // 若敌人临时变向，后续折线仍不能扫到己方。
                    if(now && j<path.length-1){
                        let tail=path[j].d+.001;
                        if(rayHit(path,m,17.6,tail)<1200)return;
                        for(let ally of victims)if(ally.team===m.team&&rayHit(path,ally,28,tail)<1200)return;
                    }
                    top=score;best={a:f,fire:now&&m.cooldown<.101,ls:true,b:now?1650:shield?52:125,lock:now};
                }
                return;
            }
        }
    }
    for(let e of foes){
        let f=dir(m,e),t=cap(.017,abs(wrap(f-m.angle))/3.84,.12);
        probe(f);probe(at(e.y-m.y+e.vy*t,e.x-m.x+e.vx*t));
        let lim=Math.min(.38,11/Math.max(dist(m,e),28));
        probe(f+lim);probe(f-lim);
    }
    if(top<558){
        for(let j=0;j<23;j++){
            let f=m.angle+((j%2?1:-1)*Math.ceil(j/2)*.034);
            probe(f);if(top>570)break;
        }
    }
    if(top<0){
        for(let j=0;j<36;j++)probe(m.angle+.388+(j+(s.tick*.38197%1))*.153);
    }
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
    if(m.weapon==='laser')return laser(s,api,foes);
    if(m.cooldown>.34||m.ammo<(sp?3:1))return null;
    if(s.items.some(p=>p.type!=='shield'&&dist(p,m)<36))return null;
    for(let e of foes){
        let d=dist(m,e),f=dir(m,e),turn=abs(wrap(f-m.angle));
        if(d>380 || (d>170&&m.ammo<2))continue;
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
function decide(s,api){
    if(!walls)prep(s);
    const m=s.me,foes=s.tanks.filter(e=>e.alive&&e.team!==m.team).sort((a,b)=>dist(a,m)-dist(b,m));
    if(!foes.length)return {angle:m.angle,move:0,fire:false};
    const guns=ambush(s,api,foes),g=chooseGoal(s,api,foes,guns),gun=aim(s,api,foes);
    const near=closeThreat(s,api,foes),dg=dist(m,g),nt=cap(3,Math.round(dg/5.4),14);
    const edge=s.remaining<18&&s.remaining*46-dist(m,center)<220;
    const bs=threats(s,api,22),N=Math.max(nt,bs.length-1,edge?22:near?18:guns.length?14:6);
    const ws=localWalls(s,m,N*5.4+1);
    const other=s.tanks.filter(e=>e.alive&&e.id!==m.id&&dist(m,e)<150);
    let best=-1e12,res,bestRisk=0;
    // 一次只执行前 0.1 秒。余下的轨迹用于比较过墙、刹车、倒车和开火的后果。
    function test(a,v,shot,change=0){
        let initial=v;
        let x=m.x,y=m.y,f=m.angle,sc=0,danger=0,prog=0;
        if(shot)sc+=gun.b*(gun.ls&&gun.fire?1:1-pressure*.6);
        if(v&&v===oldMove&&abs(wrap(a-oldAngle))<.25)sc+=1.6;
        if(v*oldMove<0)sc-=2.6;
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
            if(near&&(i===4||i===9||i===15))sc-=pointBlank(x,y,i,near)*(1-pressure*.7);
            if(edge){
                let margin=(s.remaining-i*.05)*46-sqrt(sq(x-640)+sq(y-320));
                if(margin<=0){sc-=200000-i*6000;break}
                if(margin<26)sc-=(26-margin)*.08;
                if(s.remaining<2.8 && i===2)sc+=4*margin;
            }
            if(guns.length&&(i===2||i===7||i===14)){
                for(let e of guns){
                    let d=sqrt(sq(x-e.x)+sq(y-e.y));
                    let weight=1-.76*pressure;
                    if(e.d<535)sc+=weight*(d-e.d)*(i===7 ? 0.38:.17);
                    if(d<735){
                        let los=api.clear(x,y,e.x,e.y,2);
                        let px=i===2?e.px:e.fx,py=i===2?e.py:e.fy;
                        if(!los&&(px!==e.x||py!==e.y))los=api.clear(x,y,px,py,1.8);
                        if(los)sc-=weight*(i===2?335:i===7?230:105)*(1.35+Math.max(0,1-abs(wrap(at(y-e.y,x-e.x)-e.a))));
                    }
                }
            }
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
    if(edge&&dist(m,center)<65){
        let u=dir(m,center),r=cap(.01,dg/10.8,1);
        test(f,r,false,3);test(wrap(f+PI),-r,false,3);
        test(u,1,false,3);test(wrap(u+PI),-1,false,3);
    }
    if(dg>12)test(abs(wrap(f-m.angle))<1.57?f:wrap(f+PI),0,false);
    if(gun){if(!gun.lock){test(gun.a,1,true);test(gun.a,-1,true)}test(gun.a,0,true)}
    test(m.angle,0,false);
    for(let j=0;j<12;j++)test(wrap(m.angle+(j-6)*.524),j<3||j>9?-1:1,false);
    if(bestRisk>75 && guns.length<2 && s.bullets.length<=9 && ws.length<22){
        for(let j=-1;j<=1;j++){
            let u=wrap(m.angle+j*.98);
            for(let v=-1;v<=1;v+=2){test(u,v,false,1);test(u,v,false,2)}
        }
    }
    if(!res||!Number.isFinite(res.angle)||!Number.isFinite(res.move))return {angle:m.angle,move:0,fire:false};
    oldAngle=res.angle;oldMove=res.move;
    return res;
}
