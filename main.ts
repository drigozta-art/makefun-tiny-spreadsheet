import{readFileSync as R,writeFileSync as W,readdirSync as RD,existsSync as EX}from"fs"
import{join as J,dirname as DN}from"path"
const E=c=>({e:c}),DV=E('#DIV/0!'),VL=E('#VALUE!'),RF=E('#REF!'),NM=E('#NAME?'),NA=E('#N/A'),NU=E('#NUM!'),CI=E('#CIRC!'),
iA=Array.isArray,iE=v=>v&&typeof v=='object'&&!iA(v),ty=v=>v==null?3:typeof v=='number'?0:typeof v=='string'?1:2,ck=v=>{if(iE(v))throw v},th=e=>{throw e},
fm=n=>Number(n.toPrecision(15))+'',B0=Date.UTC(1899,11,31),mn=Math.min,mx=Math.max,uc=s=>s.toUpperCase(),ti=v=>Math.trunc(tn(v))
const sv=s=>{if(s==0)return[1900,1,0];if(s==60)return[1900,2,29];let d=new Date(B0+(s>60?s-1:s)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()]}
function pn(t){t=(t+'').trim();if(!t)return null;let p=1;if(t.endsWith('%')){p=.01;t=t.slice(0,-1)}return/^[+-]?(\d+\.?\d*|\.\d+)(e[+-]?\d+)?$/i.test(t)?+t*p:null}
function tn(v){ck(v);let t=ty(v);if(t==0)return v;if(t==2)return v?1:0;if(t==3)return 0;let x=pn(v);if(x==null)th(VL);return x}
function ts(v){ck(v);let t=ty(v);return t==1?v:t==0?fm(v):t==2?v?'TRUE':'FALSE':''}
function tb(v){ck(v);let t=ty(v);if(t==2)return v;if(t==0)return v!=0;if(t==3)return!1;let u=uc(v.trim());if(u=='TRUE'||u=='FALSE')return u=='TRUE';th(VL)}
function cm(a,b){ck(a);ck(b);if(a==null&&b==null)return 0;if(a==null)a=[0,'',false][ty(b)];if(b==null)b=[0,'',false][ty(a)];if(iA(a)||iA(b))throw VL;let x=ty(a),y=ty(b);if(x!=y)return x<y?-1:1;if(x==0)return a<b?-1:a>b?1:0;if(x==2)return a==b?0:a?1:-1;let p=a.toLowerCase(),q=b.toLowerCase();return p<q?-1:p>q?1:0}
function cr(s){let m=s.match(/^\$?([A-Za-z]+)\$?(\d+)$/);if(!m)return null;let c=0,u=uc(m[1]);for(let ch of u)c=c*26+ch.charCodeAt(0)-64;let r=+m[2];return c<1||c>16384||r<1||r>1048576?{e:RF}:{c,r,k:u+r}}
const cn=c=>{let s='';while(c>0){let m=(c-1)%26;s=String.fromCharCode(65+m)+s;c=(c-1)/26|0}return s}
function ps(s){let T=[],re=/\s*(?:"((?:[^"]|"")*)"|(\d+\.?\d*(?:e[+-]?\d+)?|\.\d+(?:e[+-]?\d+)?)|(\$?[A-Za-z_][\w$.]*)|(<=|>=|<>|[=<>+\-*\/%^(),:]))/gi,m;while(m=re.exec(s)){T.push(m[1]!=null?['s',m[1].replace(/""/g,'"')]:m[2]?['n',+m[2]]:m[3]?['w',m[3]]:['o',m[4]]);if(re.lastIndex>=s.length)break}if(s.slice(re.lastIndex).trim())th(NM);T.push(['o','']);let p=0,pk=()=>T[p],nx=()=>T[p++],PR={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'+':2,'-':2,'*':3,'/':3,'^':4}
function ex(mp){let l=un();while(PR[pk()[1]]>=mp){let o=nx()[1];l=['o',o,l,ex(PR[o]+1)]}return l}
function un(){if(pk()[1]=='-'||pk()[1]=='+')return['u',nx()[1],un()];let x=prim();while(pk()[1]=='%'){nx();x=['u','%',x]}return x}
function prim(){let t=nx();if('ns'.includes(t[0]))return t;if(t[1]=='('){let x=ex(1);if(nx()[1]!=')')th(NM);return x}if(t[0]=='w'){let w=t[1];if(pk()[1]=='('){nx();let a=[];if(pk()[1]!=')')do{a.push(ex(1))}while(pk()[1]==','&&nx());if(nx()[1]!=')')th(NM);return['f',uc(w),a]}let u=uc(w);if(u=='TRUE'||u=='FALSE')return['b',u=='TRUE'];let r=cr(w);if(!r)th(NM);if(r.e)return['e',RF.e];if(pk()[1]==':'){nx();let t2=nx(),r2=t2[0]=='w'?cr(t2[1]):null;if(!r2)th(NM);if(r2.e)return['e',RF.e];return['g',r,r2]}return['r',r]}th(NM)}
let x=ex(1);if(pk()[1]!='')th(NM);return x}
function tp(raw){if(!raw)return null;let w=raw.trim(),u=uc(w);if(u=='TRUE'||u=='FALSE')return u=='TRUE';if(/^#(DIV\/0|VALUE|REF|NAME\?|N\/A|NUM|CIRC)!?$/.test(u))return E(u);let x=pn(raw);return x!=null&&/^[+-]?[\d.]/.test(w)?isFinite(x)?x:NU:raw}
function bk(text){let Cs=new Map;for(let line of text.split(/\r?\n/)){let t=line.indexOf('\t');if(t<0)continue;let r=cr(line.slice(0,t).trim()),raw=line.slice(t+1);if(!r||r.e)continue;let c={k:r.k,f:raw[0]=='=',ast:null};if(c.f){try{c.ast=ps(raw.slice(1))}catch(e){c.ast=['e',NM.e]}}else c.val=tp(raw);Cs.set(r.k,c)}
function dp(a,o){if(!iA(a))return;if(a[0]=='r')o.push(a[1].k);else if(a[0]=='g'){let r1=a[1],r2=a[2];for(let k of Cs.keys()){let r=cr(k);if(r.c>=mn(r1.c,r2.c)&&r.c<=mx(r1.c,r2.c)&&r.r>=mn(r1.r,r2.r)&&r.r<=mx(r1.r,r2.r))o.push(k)}}else a.forEach(x=>dp(x,o))}
let CC=new Set;for(let c of Cs.values()){if(!c.f)continue;let seen=new Set,st=[];dp(c.ast,st);while(st.length){let k=st.pop();if(k==c.k){CC.add(k);break}if(seen.has(k))continue;seen.add(k);let d=Cs.get(k);if(d&&d.f)dp(d.ast,st)}}
function gt(k){let c=Cs.get(k);if(!c)return null;if(!c.f)return c.val;if(CC.has(k))return CI;if(c.val!==void 0)return c.val;try{c.val=ev(c.ast)}catch(e){c.val=iE(e)?e:VL}return c.val}
function rg(a){let r1=a[1],r2=a[2],rs=[];for(let r=mn(r1.r,r2.r);r<=mx(r1.r,r2.r);r++){let rw=[];for(let c=mn(r1.c,r2.c);c<=mx(r1.c,r2.c);c++)rw.push(gt(cn(c)+r));rs.push(rw)}return rs}
function ag(A,mode){let ns=[],M=mode[0];for(let a of A){let v=ev(a);if(iA(v)){for(let r of v)for(let x of r){if(iE(x)){if(M=='C')continue;th(x)}if(ty(x)==0)ns.push(x)}}else{if(iE(v))th(v);if(M=='C'){if(ty(v)==0||ty(v)==2||ty(v)==1&&pn(v)!=null)ns.push(1);continue}if(v==null)continue;ns.push(tn(v))}}if(M=='C')return ns.length;let s=ns.reduce((x,y)=>x+y,0),r=M=='S'?s:M=='A'?ns.length?s/ns.length:null:mode[1]=='I'?ns.length?mn(...ns):0:ns.length?mx(...ns):0;if(r==null)th(DV);if(!isFinite(r))th(NU);return r}
function ev(a){let t=a[0];if('nsb'.includes(t))return a[1];if(t=='e')th(E(a[1]));if(t=='r')return gt(a[1].k);if(t=='g')return rg(a);if(t=='u'){let n=tn(ev(a[2]));return a[1]=='%'?n/100:a[1]=='-'?-n:n}if(t=='f')return fn(a[1],a[2]);let o=a[1];if('=<>'.includes(o[0])){let c=cm(ev(a[2]),ev(a[3]));return o=='='?c==0:o=='<>'?c!=0:o=='<'?c<0:o=='>'?c>0:o=='<='?c<=0:c>=0}let l=tn(ev(a[2])),r=tn(ev(a[3])),z=o=='+'?l+r:o=='-'?l-r:o=='*'?l*r:o=='/'?r==0?DV:l/r:l==0&&r<0?DV:l**r;if(iE(z))th(z);if(!isFinite(z))th(NU);return z}
function sr(f,lk,t2){if(t2==0){for(let i=0;i<f.length;i++){if(iE(f[i]))th(f[i]);if(cm(lk,f[i])==0)return i}return-1}let b=-1;for(let i=0;i<f.length;i++){if(iE(f[i]))th(f[i]);let c=cm(f[i],lk);if(t2>0?c<=0:c>=0)b=i}return b}
function fn(name,A){let n=A.length,q=i=>ev(A[i])
if(name=='IF'){if(n<2||n>3)th(VL);return tb(q(0))?q(1):n==3?q(2):!1}
if(['SUM','AVERAGE','MIN','MAX','COUNT'].includes(name)){if(!n)th(VL);return ag(A,name)}
if(name=='CONCAT'){let o='';for(let a of A){let v=ev(a);for(let x of iA(v)?v.flat():[v])o+=ts(x)}return o}
if(['LEFT','RIGHT','LEN'].includes(name)){let s=ts(q(0));if(name=='LEN'){if(n!=1)th(VL);return[...s].length}if(n<1||n>2)th(VL);let k=n==2?ti(q(1)):1;if(k<0)th(VL);let ch=[...s];return(name[0]=='L'?ch.slice(0,k):ch.slice(mx(0,ch.length-k))).join('')}
if(name=='DATE'){if(n!=3)th(VL);let[y,m,d]=A.map(a=>ti(ev(a)));if(y<0||y>9999)th(NU);if(y<1900)y+=1900;if(y==1900&&m==2&&d==29)return 60;let s=(Date.UTC(y,m-1,d)-B0)/864e5;if(s>=60)s++;if(s<0||s>2958465)th(NU);return s}
if(['YEAR','MONTH','DAY'].includes(name)){if(n!=1)th(VL);let s=ti(q(0));if(s<0||s>2958465)th(NU);let c=sv(s);return c[name=='YEAR'?0:name=='MONTH'?1:2]}
if(name=='INDEX'){if(n<2||n>3)th(VL);let v=q(0);ck(v);let rs=iA(v)?v:[[v]],R=rs.length,W=rs[0].length,r=ti(q(1)),c=1;if(n==3)c=ti(q(2));else if(R==1&&W>1){c=r;r=1}else if(R>1&&W>1)c=0;if(r<0||c<0||(r==0&&c==0))th(VL);if(r==0){if(c>W)th(RF);return rs.map(x=>[x[c-1]])}if(c==0){if(r>R)th(RF);return[rs[r-1]]}if(r>R||c>W)th(RF);let x=rs[r-1][c-1];return x==null?0:x}
if(name=='MATCH'){if(n<2||n>3)th(VL);let lk=q(0);ck(lk);let v=q(1);ck(v);let f=iA(v)?v.flat():[v],t2=n==3?ti(q(2)):1,b=sr(f,lk,t2);if(b<0)th(NA);return b+1}
if(name=='VLOOKUP'){if(n<3||n>4)th(VL);let lk=q(0);ck(lk);let v=q(1);ck(v);let rs=iA(v)?v:[[v]],c=ti(q(2));if(c<1)th(VL);if(c>rs[0].length)th(RF);let t2=n==4?tb(q(3))?1:0:1,b=sr(rs.map(r=>r[0]),lk,t2);if(b<0)th(NA);let x=rs[b][c-1];return x==null?0:x}
th(NM)}
let out=[];for(let c of Cs.values()){if(!c.f)continue;let v=gt(c.k),t=ty(v);out.push(c.k+'\t'+(iE(v)?v.e:iA(v)?VL.e:t==0?fm(v):t==1?JSON.stringify(v):t==2?v?'TRUE':'FALSE':v==null?'0':VL.e))}return out.join('\n')+(out[0]?'\n':'')}
function fd(dir,d,o){if(d>4)return;try{var es=RD(dir,{withFileTypes:!0})}catch(e){return}for(let e of es){let p=J(dir,e.name);if(e.isDirectory())fd(p,d+1,o);else if(e.name=='workbook.txt')o.push(p)}}
let Fs=[];fd(EX('/input')?'/input':process.cwd(),0,Fs)
for(let f of Fs){try{W(J(DN(f),'values.txt'),bk(R(f,'utf8')))}catch(e){}}
