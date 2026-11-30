import { readdirSync, readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const NODE_BUDGET_PER_CUBE = 1_500_000;
const SAFETY_22_NODES = 320_000;
const PHASE1_MAX_SOLUTIONS = 42_000; // per frame and depth
const PHASE2_NODE_CAP = 14_000;
const ENDGAME_DEPTH = 7;
const ENDGAME_BITS = 21;

const FACES = 'URFDLB';
const CORNER_FACELET = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const CORNER_COLOR = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const EDGE_FACELET = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const EDGE_COLOR = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];
const SOLVED_TEXT = [...FACES].map(x => x.repeat(9)).join('');

const zeros = n => Array(n).fill(0);
const range = n => Array.from({length:n}, (_,i) => i);
function identity() {
  return {cp:range(8), co:zeros(8), ep:range(12), eo:zeros(12)};
}

const quarter = [
  {cp:[3,0,1,2,4,5,6,7], co:zeros(8), ep:[3,0,1,2,4,5,6,7,8,9,10,11], eo:zeros(12)},
  {cp:[4,1,2,0,7,5,6,3], co:[2,0,0,1,1,0,0,2], ep:[8,1,2,3,11,5,6,7,4,9,10,0], eo:zeros(12)},
  {cp:[1,5,2,3,0,4,6,7], co:[1,2,0,0,2,1,0,0], ep:[0,9,2,3,4,8,6,7,1,5,10,11], eo:[0,1,0,0,0,1,0,0,1,1,0,0]},
  {cp:[0,1,2,3,5,6,7,4], co:zeros(8), ep:[0,1,2,3,5,6,7,4,8,9,10,11], eo:zeros(12)},
  {cp:[0,2,6,3,4,1,5,7], co:[0,1,2,0,0,2,1,0], ep:[0,1,10,3,4,5,9,7,8,2,6,11], eo:zeros(12)},
  {cp:[0,1,3,7,4,5,2,6], co:[0,0,1,2,0,0,2,1], ep:[0,1,2,11,4,5,6,10,8,9,3,7], eo:[0,0,0,1,0,0,0,1,0,0,1,1]}
];

function product(a,b,c=identity()) {
  for (let i=0;i<8;i++) {
    const j=b.cp[i];
    c.cp[i]=a.cp[j];
    c.co[i]=(a.co[j]+b.co[i])%3;
  }
  for (let i=0;i<12;i++) {
    const j=b.ep[i];
    c.ep[i]=a.ep[j];
    c.eo[i]=a.eo[j]^b.eo[i];
  }
  return c;
}
function inverse(a) {
  const b=identity();
  for (let i=0;i<8;i++) {
    b.cp[a.cp[i]]=i;
    b.co[a.cp[i]]=(3-a.co[i])%3;
  }
  for (let i=0;i<12;i++) {
    b.ep[a.ep[i]]=i;
    b.eo[a.ep[i]]=a.eo[i];
  }
  return b;
}
const M=[];
for (const q of quarter) {
  const h=product(q,q);
  M.push(q,h,product(h,q));
}
const face=M.map((_,i)=>Math.floor(i/3));
const invMove=m=>3*face[m]+2-m%3;
const P1=range(18);
const P2=P1.filter(m=>face[m]%3===0 || m%3===1);
const NON_P2=P1.filter(m=>!P2.includes(m));

function solved(c) {
  return c.cp.every((p,i)=>p===i && !c.co[i]) &&
         c.ep.every((p,i)=>p===i && !c.eo[i]);
}
function verifies(c,path) {
  if (!path) return false;
  for (const m of path) c=product(c,M[m]);
  return solved(c);
}

function parity(p) {
  let s=0;
  for (let i=1;i<p.length;i++) for (let j=0;j<i;j++) s^=+(p[i]<p[j]);
  return s;
}
function decode(text,cf,ef) {
  const c=identity();
  let twist=0,flip=0;
  for (let i=0;i<8;i++) {
    const a=cf[i].map(k=>text[k]);
    const o=a.findIndex(ch=>ch==='U'||ch==='D');
    if (o<0) return null;
    const p=CORNER_COLOR.indexOf(a[o]+a[(o+1)%3]+a[(o+2)%3]);
    if (p<0) return null;
    c.cp[i]=p;
    c.co[i]=o;
    twist+=o;
  }
  for (let i=0;i<12;i++) {
    const [a,b]=ef[i].map(k=>text[k]);
    let p=EDGE_COLOR.indexOf(a+b),o=0;
    if (p<0) { o=1; p=EDGE_COLOR.indexOf(b+a); }
    if (p<0) return null;
    c.ep[i]=p; c.eo[i]=o; flip^=o;
  }
  if (new Set(c.cp).size!==8 || new Set(c.ep).size!==12 ||
      twist%3 || flip || parity(c.cp)!==parity(c.ep)) return null;
  const out=[...SOLVED_TEXT];
  for (let i=0;i<8;i++) for (let k=0;k<3;k++)
    out[cf[i][(k+c.co[i])%3]]=CORNER_COLOR[c.cp[i]][k];
  for (let i=0;i<12;i++) for (let k=0;k<2;k++)
    out[ef[i][k^c.eo[i]]]=EDGE_COLOR[c.ep[i]][k];
  return out.join('')===text ? c : null;
}

// The listed addresses contain overlaps (for example address 1 occurs in
// both URF and UB). Also support the specified outside-view 3x3 net,
// computing its addresses from the face normals rather than cubie moves.
function netAddresses(colors) {
  const normal=[[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
  const right=[[1,0,0],[0,0,-1],[1,0,0],[1,0,0],[0,0,1],[-1,0,0]];
  const down=[[0,0,1],[0,-1,0],[0,-1,0],[0,0,-1],[0,-1,0],[0,-1,0]];
  const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  return colors.map(s=>{
    const fs=[...s].map(ch=>FACES.indexOf(ch));
    const p=[0,0,0];
    for (const f of fs) for (let k=0;k<3;k++) p[k]+=normal[f][k];
    return fs.map(f=>9*f+4+3*dot(p,down[f])+dot(p,right[f]));
  });
}
const netC=netAddresses(CORNER_COLOR), netE=netAddresses(EDGE_COLOR);
function parse(text) {
  if (!/^[URFDLB]{54}$/.test(text)) return null;
  for (let i=0;i<6;i++) if (text[9*i+4]!==FACES[i]) return null;
  return decode(text,CORNER_FACELET,EDGE_FACELET) || decode(text,netC,netE);
}

const pop=new Uint8Array(4096);
for (let i=1;i<4096;i++) pop[i]=pop[i>>1]+(i&1);
const fact=[1];
for (let i=1;i<=8;i++) fact.push(fact[i-1]*i);
function permRank(p,start,n) {
  let mask=(1<<n)-1,r=0;
  for (let i=0;i<n-1;i++) {
    const bit=1<<(p[start+i]-start);
    r=r*(n-i)+pop[mask&(bit-1)];
    mask^=bit;
  }
  return r;
}
function setPerm(p,start,n,r) {
  const a=range(n);
  for (let i=0;i<n;i++) {
    const t=fact[n-1-i],j=Math.floor(r/t);
    r%=t;
    p[start+i]=start+a.splice(j,1)[0];
  }
}
function getTw(c) {
  let r=0;
  for (let i=0;i<7;i++) r=r*3+c.co[i];
  return r;
}
function setTw(c,r) {
  let t=0;
  for (let i=6;i>=0;i--) {
    const a=r%3;
    c.co[i]=a; t+=a; r=(r/3)|0;
  }
  c.co[7]=(24-t)%3;
}
function getFl(c) {
  let r=0;
  for (let i=0;i<11;i++) r=2*r+c.eo[i];
  return r;
}
function setFl(c,r) {
  let t=0;
  for (let i=10;i>=0;i--) { t^=c.eo[i]=r&1; r>>=1; }
  c.eo[11]=t;
}
const masks=[0xf00], maskIndex=new Uint16Array(4096);
for (let i=0;i<0xf00;i++) if (pop[i]===4) {
  maskIndex[i]=masks.length;
  masks.push(i);
}
function getSl(c) {
  let bits=0;
  for (let i=0;i<12;i++) if (c.ep[i]>=8) bits|=1<<i;
  return maskIndex[bits];
}
function setSl(c,r) {
  let u=0,s=8;
  for (let i=0;i<12;i++) c.ep[i]=(masks[r]>>i)&1 ? s++ : u++;
}
function transitions(n,moves,set,get) {
  const a=new Uint16Array(n*moves.length), temp=identity();
  for (let i=0;i<n;i++) {
    const c=identity();
    set(c,i);
    let k=i*moves.length;
    for (const m of moves) a[k++]=get(product(c,M[m],temp));
  }
  return a;
}

function pairDistances(a,b,k) {
  const width=b.length/k;
  const tab=new Uint8Array((a.length/k)*width).fill(255);
  const off=Int32Array.from(a,v=>v*width);
  let count=1,d=0;
  tab[0]=0;
  while (count<tab.length) {
    const backward=count>tab.length*0.28;
    let added=0;
    for (let i=0;i<tab.length;i++) {
      if (tab[i] !== (backward?255:d)) continue;
      const x=Math.floor(i/width);
      const p=x*k,q=(i-x*width)*k;
      if (backward) {
        for (let m=0;m<k;m++) if (tab[off[p+m]+b[q+m]]===d) {
          tab[i]=d+1; added++; break;
        }
      } else {
        for (let m=0;m<k;m++) {
          const j=off[p+m]+b[q+m];
          if (tab[j]===255) { tab[j]=d+1; added++; }
        }
      }
    }
    if (!added) break;
    count+=added; d++;
  }
  return tab;
}

let twM,flM,slM,cpM,epM,spM,twSl,flSl,twFl,cpSl,epSl;
let keys,entries;
const hashMask=(1<<ENDGAME_BITS)-1;
function hashSlot(key,s) {
  let x=Math.imul(key,0x9e3779b1)^Math.imul(s+1,0x85ebca6b);
  x=Math.imul(x^(x>>>16),0x7feb352d);
  let i=(x^(x>>>15))&hashMask;
  while (keys[i] && (keys[i]!==key || entries[i]>>>8!==s)) i=(i+1)&hashMask;
  return i;
}
function buildEndgame() {
  // Exact joint (corner, UD edge, slice permutation) distances near home.
  // The low nibble stores a move toward home, for immediate reconstruction.
  keys=new Uint32Array(hashMask+1);
  entries=new Uint16Array(hashMask+1);
  const q=new Uint32Array(hashMask+1);
  const home=hashSlot(1,0);
  q[0]=home; keys[home]=1;
  const back=P2.map(m=>P2.indexOf(invMove(m)));
  let head=0,tail=1;
  for (let d=1;d<=ENDGAME_DEPTH;d++) {
    const end=tail;
    while (head<end) {
      const i=q[head++],key=keys[i]-1;
      const c=Math.floor(key/40320)*10,e=key%40320*10,s=(entries[i]>>>8)*10;
      for (let k=0;k<10;k++) {
        const newKey=1+cpM[c+k]*40320+epM[e+k],newS=spM[s+k];
        const j=hashSlot(newKey,newS);
        if (!keys[j]) {
          keys[j]=newKey;
          entries[j]=newS*256+d*16+back[k];
          q[tail++]=j;
        }
      }
    }
  }
}
function buildTables() {
  if (entries) return;
  twM=transitions(2187,P1,setTw,getTw);
  flM=transitions(2048,P1,setFl,getFl);
  slM=transitions(495,P1,setSl,getSl);
  cpM=transitions(40320,P2,(c,r)=>setPerm(c.cp,0,8,r),c=>permRank(c.cp,0,8));
  epM=transitions(40320,P2,(c,r)=>setPerm(c.ep,0,8,r),c=>permRank(c.ep,0,8));
  spM=transitions(24,P2,(c,r)=>setPerm(c.ep,8,4,r),c=>permRank(c.ep,8,4));
  twSl=pairDistances(twM,slM,18);
  flSl=pairDistances(flM,slM,18);
  twFl=pairDistances(twM,flM,18);
  cpSl=pairDistances(cpM,spM,10);
  epSl=pairDistances(epM,spM,10);
  buildEndgame();
}

// Canonical order of commuting opposite-face moves.
function allowed(last,f) { return f!==last && last!==f+3; }
const mask1=range(7).map((_,last)=>P1.reduce((a,m)=>a|(allowed(last===6?-1:last,face[m])?1<<m:0),0));
const lastMask=NON_P2.reduce((a,m)=>a|(1<<m),0);
const next2=range(7).map((_,last)=>range(10).filter(k=>allowed(last===6?-1:last,face[P2[k]])));

function reducePath(path) {
  const a=path.slice();
  for (let i=1;i<a.length;) {
    const x=a[i-1],y=a[i],f=face[x],g=face[y];
    if (f===g) {
      const n=(x%3+y%3+2)%4;
      if (n) a.splice(i-1,2,3*f+n-1); else a.splice(i-1,2);
      i=Math.max(1,i-1);
    } else if (f===g+3) {
      a[i-1]=y; a[i]=x; i=Math.max(1,i-1);
    } else i++;
  }
  return a;
}

// URF-diagonal rotations preserve turn handedness and cycle the three
// possible choices of the U/D axis. Relabel both positions and stickers.
function rotate(c,map) {
  const b=identity();
  function part(colors,ap,ao,bp,bo) {
    const n=colors[0].length;
    const rel=s=>[...s].map(ch=>FACES[map[FACES.indexOf(ch)]]).join('');
    const labels=colors.map(rel);
    const idx=labels.map(s=>colors.findIndex(t=>[...s].every(ch=>t.includes(ch))));
    const shift=labels.map((s,i)=>colors[idx[i]].indexOf(s[0]));
    for (let i=0;i<ap.length;i++) {
      const p=ap[i];
      bp[idx[i]]=idx[p];
      bo[idx[i]]=(ao[i]+shift[i]-shift[p]+n)%n;
    }
  }
  part(CORNER_COLOR,c.cp,c.co,b.cp,b.co);
  part(EDGE_COLOR,c.ep,c.eo,b.ep,b.eo);
  return b;
}
function makeFrame(c,map,rev,extra=-1) {
  const t=getTw(c),f=getFl(c),s=getSl(c);
  return {c,map,rev,extra,t,f,s,h:Math.max(twSl[t*495+s],flSl[f*495+s],twFl[t*2048+f])};
}

function solve(original) {
  if (solved(original)) return [];
  buildTables();
  const idMap=range(6);
  const root=makeFrame(original,idMap,false);
  let frame=root,nodes=0,limit=0,leafLimit=0,leaves=0,p2Limit=0;
  let best=null,safety=null,firstOnly=true,ceiling=22;
  const path1=new Uint8Array(40),path2=new Uint8Array(40);
  const prefix=range(40).map(()=>identity());
  let cached=0,plen=0;

  function accept(p2len) {
    let a=Array.from(path1.subarray(0,plen)).concat(Array.from(path2.subarray(0,p2len)));
    if (frame.extra>=0) a.push(frame.extra);
    a=a.map(m=>frame.map[face[m]]*3+m%3);
    if (frame.rev) a=a.reverse().map(invMove);
    a=reducePath(a);
    if ((!best || a.length<best.length) && verifies(original,a)) {
      best=a;
      if (!safety) safety=a;
    }
  }
  function dfs2(c,e,s,left,at,last) {
    if (nodes>=p2Limit) return false;
    nodes++;
    if (left<=ENDGAME_DEPTH) {
      let j=hashSlot(1+c*40320+e,s);
      if (!keys[j]) return false;
      const d=(entries[j]>>4)&15;
      if (d>left) return false;
      for (let i=0;i<d;i++) {
        const k=entries[j]&15;
        path2[at++]=P2[k];
        c=cpM[c*10+k]; e=epM[e*10+k]; s=spM[s*10+k];
        if (i+1<d) j=hashSlot(1+c*40320+e,s);
      }
      accept(at);
      return true;
    }
    const moves=next2[last],r=left-1;
    c*=10; e*=10; s*=10;
    for (let i=0;i<moves.length;i++) {
      const k=moves[i],ss=spM[s+k],cc=cpM[c+k];
      if (cpSl[cc*24+ss]>r) continue;
      const ee=epM[e+k];
      if (epSl[ee*24+ss]>r) continue;
      path2[at]=P2[k];
      if (dfs2(cc,ee,ss,r,at+1,face[P2[k]])) return true;
      if (nodes>=p2Limit) break;
    }
    return false;
  }
  function complete() {
    leaves++;
    const max=Math.min(18,(best?best.length-1:ceiling)-plen-(frame.extra>=0?1:0));
    if (max<0) return;
    // Replay only the changed part of the prefix. Inside G1 the orientation
    // arrays aren't needed to initialize the three permutation coordinates.
    for (;cached<plen;cached++) {
      const m=M[path1[cached]],a=prefix[cached],b=prefix[cached+1];
      for (let i=0;i<8;i++) b.cp[i]=a.cp[m.cp[i]];
      for (let i=0;i<12;i++) b.ep[i]=a.ep[m.ep[i]];
    }
    const a=prefix[plen],c=permRank(a.cp,0,8),s=permRank(a.ep,8,4);
    const ch=cpSl[c*24+s];
    if (ch>max) return;
    const e=permRank(a.ep,0,8),h=Math.max(ch,epSl[e*24+s]);
    p2Limit=Math.min(limit,nodes+(ceiling>22 && !best ? 250_000 : PHASE2_NODE_CAP));
    for (let d=Math.max(h,Math.min(max,ENDGAME_DEPTH));d<=max && nodes<p2Limit;d++) {
      if (dfs2(c,e,s,d,0,6)) break;
    }
  }
  function dfs1(t,f,s,left,at,last) {
    nodes++;
    if (!left) { complete(); return; }
    let bits=mask1[last];
    if (left===1) bits&=lastMask;
    const r=left-1,tt=t*18,ff=f*18,ss=s*18;
    while (bits) {
      const m=31-Math.clz32(bits&-bits);
      bits&=bits-1;
      const ns=slM[ss+m],nt=twM[tt+m];
      if (twSl[nt*495+ns]>r) continue;
      const nf=flM[ff+m];
      if (flSl[nf*495+ns]>r || twFl[nt*2048+nf]>r) continue;
      if (nodes>=limit) return;
      path1[at]=m;
      if (cached>at) cached=at;
      dfs1(nt,nf,ns,r,at+1,face[m]);
      if (nodes>=limit || leaves>=leafLimit ||
          (best && (firstOnly || plen+(frame.extra>=0?1:0)>=best.length))) return;
    }
  }
  function search(fr,d,absoluteLimit,cap) {
    if (d<fr.h || nodes>=absoluteLimit) return;
    frame=fr; plen=d; cached=0; prefix[0]=fr.c;
    limit=Math.min(NODE_BUDGET_PER_CUBE,absoluteLimit);
    leaves=0; leafLimit=cap;
    if (nodes<limit) dfs1(fr.t,fr.f,fr.s,d,0,6);
  }

  for (let d=root.h;!safety && d<=13 && nodes<SAFETY_22_NODES;d++)
    search(root,d,SAFETY_22_NODES,PHASE1_MAX_SOLUTIONS);
  if (!safety) {
    // Broaden the length bound before the optimization pass if necessary.
    ceiling=30;
    for (let d=root.h;!safety && d<=13 && nodes<NODE_BUDGET_PER_CUBE;d++)
      search(root,d,NODE_BUDGET_PER_CUBE,PHASE1_MAX_SOLUTIONS);
  }
  if (!safety) return [];
  try {
    firstOnly=false;
    const variants=[],extraFrames=[];
    const rot=[1,2,0,4,5,3];
    let map=idMap;
    for (let axis=0;axis<3;axis++) {
      const back=idMap.map(f=>map.indexOf(f));
      const rotated=axis ? rotate(original,map) : original;
      for (let side=0;side<2;side++) {
        const c=side?inverse(rotated):rotated;
        variants.push(makeFrame(c,back,!!side));
        // Left multiplication corresponds to putting one fixed extra turn
        // AFTER the two-phase solution, not before phase one.
        for (const m of NON_P2)
          extraFrames.push(makeFrame(product(M[m],c),back,!!side,m));
      }
      map=map.map(f=>rot[f]);
    }
    const lower=Math.max(...variants.map(fr=>fr.h));
    for (let n=0;n<best.length && nodes<NODE_BUDGET_PER_CUBE && best.length>lower;n++) {
      const share=Math.max(1,Math.ceil((NODE_BUDGET_PER_CUBE-nodes)/10));
      for (const fr of variants) {
        if (n>=best.length || nodes>=NODE_BUDGET_PER_CUBE) break;
        search(fr,n,nodes+share,PHASE1_MAX_SOLUTIONS);
      }
      if (!n) continue;
      const smallShare=Math.max(1,Math.ceil(share/12));
      for (const fr of extraFrames) {
        if (n>=best.length || nodes>=NODE_BUDGET_PER_CUBE) break;
        search(fr,n-1,nodes+smallShare,Math.ceil(PHASE1_MAX_SOLUTIONS/10));
      }
    }
  } catch {
    return safety;
  }
  if (verifies(original,best)) return best;
  if (verifies(original,safety)) return safety;
  return safety;
}

const inputDir=process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir=process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(inputDir).sort()) {
  let text='\n';
  try {
    const cube=parse(readFileSync(join(inputDir,id,'cube.txt'),'utf8').trim());
    if (cube) {
      const path=solve(cube);
      const line=path.map(m=>FACES[face[m]]+['','2',"'"][m%3]).join(' ')+'\n';
      if (line.length<=1024) text=line;
    }
  } catch {
    // Still produce a result for a malformed instance.
  }
  try {
    const dir=join(outputDir,id);
    mkdirSync(dir,{recursive:true});
    writeFileSync(join(dir,'solution.txt'),text);
  } catch (err) {
    console.error(err.message);
  }
}
