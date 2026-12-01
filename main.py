import json,os,urllib.request as U
M=100000;B=15000
F=[];R=[];NM=[];ST=[];BM=[];BK=[];DS=(range(4),(0,2),(1,3))
for i in range(32):
 r=i//4;f=2*(i%4)+(r&1);F.append(f);R.append(r);NM.append(chr(97+f)+str(r+1))
 c=min(f,7-f);BM.append(r*6+c*4);BK.append(c*4+min(r,7-r)*4)
 for df,dr in((1,1),(1,-1),(-1,1),(-1,-1)):
  a=f+df;b=r+dr;ST.append(b*4+(a-(b&1))//2 if 0<=a<8 and 0<=b<8 else -1)
SQ={NM[i]:i for i in range(32)}
N=0;TT={};H=[0]*1024;K=[0]*512
X=Exception
def JC(pa):return len(pa)>2 or R[pa[1]]-R[pa[0]] in(2,-2)
def D(a,z):return(F[z]<F[a])*2+(R[z]<R[a])
def C(am,ak,om,ok,c,p,k,pa,ou):
 n=len(ou)
 for d in DS[0 if k else 1+c]:
  m=ST[p*4+d];l=ST[m*4+d] if m>=0 else -1
  if l<0 or not(om|ok)>>m&1 or(am|ak|om|ok)>>l&1:continue
  nm=om&~(1<<m);nk=ok&~(1<<m);na=am&~(1<<p);nb=ak&~(1<<p)
  if k:nb|=1<<l
  elif R[l]==7-7*c:ou.append(pa+[l]);continue
  else:na|=1<<l
  C(na,nb,nm,nk,c,l,k,pa+[l],ou)
 if len(ou)==n and len(pa)>1:ou.append(pa)
def CP(am,ak,om,ok,c):
 ou=[];b=am|ak
 while b:
  t=b&-b;p=t.bit_length()-1;b^=t
  C(am,ak,om,ok,c,p,ak>>p&1,[p],ou)
 return ou
def W(am,ak,om,ok,c):
 ou=[];al=am|ak|om|ok;b=am|ak
 while b:
  t=b&-b;p=t.bit_length()-1;b^=t
  for d in DS[0 if ak>>p&1 else 1+c]:
   l=ST[p*4+d]
   if l>=0 and not al>>l&1:ou.append([p,l])
 return ou
def A(am,ak,om,ok,c,pa):
 p=pa[0];k=ak>>p&1;na=am&~(1<<p);nb=ak&~(1<<p)
 for a,z in zip(pa,pa[1:]):
  if abs(R[z]-R[a])>1:
   m=ST[a*4+D(a,z)];om&=~(1<<m);ok&=~(1<<m)
 z=pa[-1]
 if k or R[z]==7-7*c:nb|=1<<z
 else:na|=1<<z
 return na,nb,om,ok
def E(am,ak,om,ok,c):
 s=0;m=0;n=0
 for b,v,t,g in((am,100,BM,1),(ak,150,BK,1),(om,100,BM,-1),(ok,150,BK,-1)):
  while b:
   x=b&-b;i=x.bit_length()-1;b^=x;w=t[i if(c==0)==(g>0) else 31-i];s+=g*(v+w);m+=g*v;n+=1
 return m*(40-n)//16+s-m+8
def O(am,ak,om,ok,c,pa,pl=0,tm=0):
 if pa==tm:return 99999
 if JC(pa):
  m=ST[pa[0]*4+D(pa[0],pa[1])]
  return 11500 if ok>>m&1 else 11000
 if pa==K[pl]:return 5000
 return min(H[pa[0]*32+pa[1]],4000)
def Q(am,ak,om,ok,c,q,a,b,pl):
 global N
 N+=1
 if N>B:raise X
 if q>=40:return 0
 cp=CP(am,ak,om,ok,c)
 if not cp:
  if not W(am,ak,om,ok,c):return -M+pl
  return E(am,ak,om,ok,c)
 st=E(am,ak,om,ok,c)
 if st>=b:return b
 a=max(a,st)
 for pa in cp:
  na,nb,no,nk=A(am,ak,om,ok,c,pa)
  s=-Q(no,nk,na,nb,1-c,0,-b,-a,pl+1)
  if s>=b:return b
  a=max(a,s)
 return a
def S(am,ak,om,ok,c,q,d,a,b,pl):
 global N
 N+=1
 if N>B:raise X
 if q>=40:return 0
 if d<=0:return Q(am,ak,om,ok,c,q,a,b,pl)
 mv=CP(am,ak,om,ok,c) or W(am,ak,om,ok,c)
 if not mv:return -M+pl
 k=(am,ak,om,ok,c,q);e=TT.get(k);tm=e[3] if e else None
 if e and e[0]>=d and(e[2]==0 or(e[2]==1 and e[1]>=b)or(e[2]==2 and e[1]<=a)):return e[1]
 mv.sort(key=lambda pa:O(am,ak,om,ok,c,pa,pl,tm),reverse=True)
 bs=-M;bm=None;al=a
 for pa in mv:
  na,nb,no,nk=A(am,ak,om,ok,c,pa)
  cq=0 if JC(pa) else q+1
  s=-S(no,nk,na,nb,1-c,cq,d-1,-b,-al,pl+1)
  if s>bs:bs,bm=s,pa
  al=max(al,s)
  if al>=b:
   if cq:
    K[pl]=pa
    H[pa[0]*32+pa[1]]+=d*d
   break
 TT[k]=(d,bs,(bs>=b)+2*(bs<=a),bm)
 return bs
def T(am,ak,om,ok,c,q,legal):
 global N,TT
 mv=[PS(s) for s in legal]
 if len(mv)==1:return legal[0]
 N=0;TT={}
 mv.sort(key=lambda pa:O(am,ak,om,ok,c,pa),reverse=True)
 best=mv[0]
 for d in range(1,100):
  try:
   bs=-M;bm=None;al=-M
   for pa in mv:
    na,nb,no,nk=A(am,ak,om,ok,c,pa)
    cq=0 if JC(pa) else q+1
    s=-S(no,nk,na,nb,1-c,cq,d-1,-M,-al,1)
    if s>bs:bs,bm=s,pa
    al=max(al,s)
  except X:break
  best=bm;mv.remove(bm);mv.insert(0,bm)
 return ''.join(NM[i] for i in best)
def PS(s):return[SQ[s[i:i+2]] for i in range(0,len(s),2)]
def V(g):
 p=g['position'];s=p[:32];c=0 if p[33]=='b' else 1;q=int(p[35:]);bd=[0]*4
 for i,ch in enumerate(s):
  if ch in'bBwW':bd['bBwW'.find(ch)]|=1<<i
 am,ak,om,ok=bd if c==0 else bd[2:]+bd[:2]
 return T(am,ak,om,ok,c,q,g['legal_moves'])
def P(p,b):
 d=json.dumps(b).encode();q=U.Request(os.environ['MAKEFUN_ENV_URL']+p,data=d)
 return json.load(U.urlopen(q))
while 1:
 g=P('/game',{})
 if g['status']=='done':break
 while g['status']=='your_move':
  g=P('/move',{'game':g['game'],'move':V(g)})
