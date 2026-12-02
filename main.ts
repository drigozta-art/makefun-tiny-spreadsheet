import{readFileSync as R,writeFileSync as W,readdirSync as RD,existsSync as EX}from"fs"
const E=c=>({e:c}),[DV,VL,RF,NM,NA,NU,CI]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(E),
iA=Array.isArray,iE=v=>v?.e!==void 0,ty=v=>v==null?3:{number:0,string:1}[typeof v]??2,ck=v=>{if(iE(v))throw v},th=e=>{throw e},
B0=Date.UTC(1899,11,31),mn=Math.min,mx=Math.max,uc=s=>s.toUpperCase(),ti=v=>Math.trunc(tn(v))
let pn=(t,p)=>{t=(t+'').trim();p=t.endsWith('%')?.01:1;if(p<1)t=t.slice(0,-1);return t&&/^[+-]?(\d+\.?\d*|\.\d+)(e[+-]?\d+)?$/i.test(t)?+t*p:null},
tn=(v,t=ty(v))=>{ck(v);return t==0?v:t==2?v?1:0:t==3?0:(pn(v)??th(VL))},
ts=(v,t=ty(v))=>{ck(v);return t==1?v:t==0?+v.toPrecision(15)+'':t==2?v?'TRUE':'FALSE':''},
tb=(v,t=ty(v),u)=>{ck(v);if(t==2)return v;if(t==0)return v!=0;if(t==3)return!1;u=uc(v.trim());return u=='TRUE'?!0:u=='FALSE'?!1:th(VL)},
cm=(a,b,x,y,p,q)=>{ck(a);ck(b);if(a==null&&b==null)return 0;a??=[0,'',!1][ty(b)];b??=[0,'',!1][ty(a)];if(iA(a)||iA(b))th(VL);x=ty(a);y=ty(b);if(x!=y)return x<y?-1:1;if(x==0)return(a>b)-(a<b);if(x==2)return a==b?0:a?1:-1;p=a.toLowerCase();q=b.toLowerCase();return(p>q)-(p<q)},
cr=(s,m=s.match(/^\$?([A-Za-z]+)\$?(\d+)$/),c=0,u,r,ch)=>{if(!m)return null;u=uc(m[1]);for(ch of u)c=c*26+ch.charCodeAt()-64;r=+m[2];return c>16384||r<1||r>1048576?{e:RF}:{c,r,k:u+r}},
cn=c=>c>26?cn((c-1)/26|0)+cn((c-1)%26+1):String.fromCharCode(64+c),
ps=(s,T=[],re=/\s*(?:"((?:[^"]|"")*)"|((?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?)|(\$?[A-Za-z_][\w$.]*)|(<=|>=|<>|[=<>+*\/%^(),:-]))/gi,m,p=0,pk=()=>T[p]||['o',''],nx=()=>T[p++],PR={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'+':2,'-':2,'*':3,'/':3,'^':4},x)=>{while(m=re.exec(s)){T.push(m[1]!=null?['s',m[1].replace(/""/g,'"')]:m[2]?['n',+m[2]]:m[3]?['w',m[3]]:['o',m[4]]);if(re.lastIndex>=s.length)break}if(s.slice(re.lastIndex).trim())th(NM)
let prim=(t=nx(),w,u,r,t2,r2,a)=>{if('ns'.includes(t[0]))return t;if(t[1]=='('){x=ex(1);if(nx()[1]!=')')th(NM);return x}if(t[0]=='w'){w=t[1];if(pk()[1]=='('){nx();a=[];if(pk()[1]!=')')do{a.push(ex(1))}while(pk()[1]==','&&nx());if(nx()[1]!=')')th(NM);return['f',uc(w),a]}u=uc(w);if(u=='TRUE'||u=='FALSE')return['b',u=='TRUE'];r=cr(w);if(!r)th(NM);if(r.e)return['e',RF.e];if(pk()[1]==':'){nx();t2=nx();r2=t2[0]=='w'?cr(t2[1]):null;if(!r2)th(NM);if(r2.e)return['e',RF.e];return['g',r,r2]}return['r',r]}th(NM)},
un=x=>{if(pk()[1]=='-'||pk()[1]=='+')return['u',nx()[1],un()];x=prim();while(pk()[1]=='%'){nx();x=['u','%',x]}return x},
ex=(mp,l=un(),o)=>{while(PR[pk()[1]]>=mp){o=nx()[1];l=['o',o,l,ex(PR[o]+1)]}return l}
x=ex(1);if(pk()[1]!='')th(NM);return x},
tp=(raw,u=uc(raw.trim()),x)=>{if(!raw)return null;if(u=='TRUE'||u=='FALSE')return u=='TRUE';if(/^#(DIV\/0|VALUE|REF|NAME\?|N\/A|NUM|CIRC)!?$/.test(u))return E(u);x=pn(raw);return x!=null?isFinite(x)?x:NU:raw},
bk=(text,Cs=new Map,t,r,raw,c,seen,st,k,d,line,CC={},v)=>{for(line of text.split(/\r?\n/)){t=line.indexOf('\t');if(t<0)continue;r=cr(line.slice(0,t).trim());raw=line.slice(t+1);if(!r||r.e)continue;c={k:r.k,f:raw[0]=='='};if(c.f){try{c.ast=ps(raw.slice(1))}catch{c.ast=['e',NM.e]}}else c.val=tp(raw);Cs.set(r.k,c)}
let dp=(a,o,r1,r2,A,B,C,D,r,k)=>{if(!iA(a))return;if(a[0]=='r')o.push(a[1].k);else if(a[0]=='g'){r1=a[1];r2=a[2];A=mn(r1.c,r2.c);B=mx(r1.c,r2.c);C=mn(r1.r,r2.r);D=mx(r1.r,r2.r);for(k of Cs.keys()){r=cr(k);if(r.c>=A&&r.c<=B&&r.r>=C&&r.r<=D)o.push(k)}}else a.forEach(x=>dp(x,o))},
gt=(k,c=Cs.get(k))=>{if(!c)return null;if(!c.f)return c.val;if(CC[k])return CI;if('val'in c)return c.val;try{c.val=ev(c.ast)}catch(e){c.val=iE(e)?e:VL}return c.val},
rg=(a,r1=a[1],r2=a[2],rs=[],rw,r,R,c,C)=>{for(r=mn(r1.r,r2.r),R=mx(r1.r,r2.r);r<=R;r++){rw=[];for(c=mn(r1.c,r2.c),C=mx(r1.c,r2.c);c<=C;c++)rw.push(gt(cn(c)+r));rs.push(rw)}return rs},
ag=(A,mode,ns=[],M=mode[0],s=0,v,x,w,a,r)=>{for(a of A){v=ev(a);if(iA(v)){for(x of v.flat()){if(iE(x)){if(M=='C')continue;th(x)}if(ty(x)==0){ns.push(x);s+=x}}}else{if(iE(v))th(v);if(M=='C'){if(v!=null&&(ty(v)!=1||pn(v)!=null))ns.push(1);continue}if(v!=null){w=tn(v);ns.push(w);s+=w}}}if(M=='C')return ns.length;if(M=='A'&&!ns.length)th(DV);r=M=='S'?s:M=='A'?s/ns.length:!ns.length?0:mode[1]=='I'?mn(...ns):mx(...ns);if(!isFinite(r))th(NU);return r},
ev=(a,t=a[0],o,l,r,z,n,c)=>{if('nsb'.includes(t))return a[1];if(t=='e')th(E(a[1]));if(t=='r')return gt(a[1].k);if(t=='g')return rg(a);if(t=='u'){n=tn(ev(a[2]));return a[1]=='%'?n/100:a[1]=='-'?-n:n}if(t=='f')return fn(a[1],a[2]);o=a[1];if('=<>'.includes(o[0])){c=cm(ev(a[2]),ev(a[3]));return{'=':c==0,'<>':c!=0,'<':c<0,'>':c>0,'<=':c<=0}[o]??c>=0}l=tn(ev(a[2]));r=tn(ev(a[3]));z=o=='+'?l+r:o=='-'?l-r:o=='*'?l*r:o=='/'?r==0?DV:l/r:l==0&&r<0?DV:l**r;if(iE(z))th(z);if(!isFinite(z))th(NU);return z},
sr=(f,lk,t2,b=-1,c,i)=>{for(i in f){if(iE(f[i]))th(f[i]);c=cm(f[i],lk);if(t2==0?c==0:t2>0?c<=0:c>=0){b=i;if(t2==0)break}}return b},
fn=(name,A,n=A.length,q=i=>ev(A[i]),ac=(a,b)=>{if(n<a||n>b)th(VL)},qv=i=>{let v=q(i);ck(v);return v},rv=i=>{let v=qv(i);return iA(v)?v:[[v]]},v,rs,R,W,r,c,lk,f,t2,b,s,k,ch,y,m,d)=>{
if(name=='IF'){ac(2,3);return tb(q(0))?q(1):n==3?q(2):!1}
if(name in{SUM:1,AVERAGE:1,MIN:1,MAX:1,COUNT:1}){ac(1,1e9);return ag(A,name)}
if(name=='CONCAT')return A.flatMap(a=>{v=ev(a);return iA(v)?v.flat():[v]}).map(x=>ts(x)).join('')
if(name in{LEFT:1,RIGHT:1,LEN:1}){s=ts(q(0));if(name=='LEN'){ac(1,1);return[...s].length}ac(1,2);k=n==2?ti(q(1)):1;if(k<0)th(VL);ch=[...s];return(name[0]=='L'?ch.slice(0,k):ch.slice(mx(0,ch.length-k))).join('')}
if(name=='DATE'){ac(3,3);[y,m,d]=A.map(a=>ti(ev(a)));if(y<0||y>9999)th(NU);if(y<1900)y+=1900;if(y==1900&&m==2&&d==29)return 60;s=(Date.UTC(y,m-1,d)-B0)/864e5;if(s>=60)s++;if(s<0||s>2958465)th(NU);return s}
if(name in{YEAR:1,MONTH:1,DAY:1}){ac(1,1);s=ti(q(0));if(s<0||s>2958465)th(NU);return(s==0?[1900,1,0]:s==60?[1900,2,29]:new Date(B0+(s>60?s-1:s)*864e5).toISOString().slice(0,10).split('-').map(Number))[name=='YEAR'?0:name=='MONTH'?1:2]}
if(name=='INDEX'){ac(2,3);rs=rv(0);R=rs.length;W=rs[0].length;r=ti(q(1));c=n==3?ti(q(2)):R==1&&W>1?r:R>1&&W>1?0:1;if(n<3&&R==1&&W>1)r=1;if(r<0||c<0||(r==0&&c==0))th(VL);if(r==0){if(c>W)th(RF);return rs.map(x=>[x[c-1]])}if(c==0){if(r>R)th(RF);return[rs[r-1]]}if(r>R||c>W)th(RF);return rs[r-1][c-1]??0}
if(name=='MATCH'){ac(2,3);lk=qv(0);f=rv(1).flat();t2=n==3?ti(q(2)):1;b=sr(f,lk,t2);if(b<0)th(NA);return +b+1}
if(name=='VLOOKUP'){ac(3,4);lk=qv(0);rs=rv(1);c=ti(q(2));if(c<1)th(VL);if(c>rs[0].length)th(RF);t2=n==4?+tb(q(3)):1;b=sr(rs.map(r=>r[0]),lk,t2);if(b<0)th(NA);return rs[b][c-1]??0}
th(NM)}
for(c of Cs.values())if(c.f){seen={};st=[];dp(c.ast,st);while(st.length){k=st.pop();if(k==c.k){CC[k]=1;break}if(!seen[k]){seen[k]=1;d=Cs.get(k);if(d&&d.f)dp(d.ast,st)}}}
return[...Cs.values()].filter(c=>c.f).map(c=>(v=gt(c.k),c.k+'\t'+(iE(v)?v.e:iA(v)?VL.e:v==null?'0':typeof v=='string'?JSON.stringify(v):ts(v))+'\n')).join('')},
fd=(dir,d,o,es,p,e)=>{if(d>4)return;try{es=RD(dir)}catch{return}for(e of es){p=dir+'/'+e;e=='workbook.txt'?o.push(p):fd(p,d+1,o)}};
let Fs=[];fd(EX('/input')?'/input':'.',0,Fs)
for(let f of Fs){try{W(f.slice(0,-12)+'values.txt',bk(''+R(f)))}catch{}}
