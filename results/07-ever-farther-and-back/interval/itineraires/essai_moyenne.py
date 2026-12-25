# controle numerique du lemme de moyenne : c' = (3/2) r^2 sin(2 phi)/R^3 + reste ; r^2 sin 2phi = (5/2) a^2 e^2 sin 2nu + d Phi/dt - termes de P
import numpy as np
from scipy.integrate import solve_ivp
def acc(xi,eta):
    g=lambda x:-x/np.linalg.norm(x)**3
    r=np.linalg.norm(xi); u=eta-xi/2; v=eta+xi/2   # q1=-xi/2, q2=xi/2 (autour du centre de la paire), q3=eta
    # q3-q2=u, q3-q1=v ; masses 1
    xi2=-2*xi/r**3+(-g(u))-(-g(v)); eta2=1.5*(g(u)+g(v)); return xi2,eta2
def el(xi,xip,eta,etap):
    r=np.linalg.norm(xi); R=np.linalg.norm(eta); cr=lambda a,b:a[0]*b[1]-a[1]*b[0]; c=cr(xi,xip); co=cr(eta,etap); e=np.array([xip[1],-xip[0]])*c/2-xi/r; f=np.array([etap[1],-etap[0]])*co/3-eta/R; a=-1/(xip@xip/2-2/r); return c,co,e,f,a,r,R
def Us(xi,e,a):
    em=np.linalg.norm(e); ch=e/em; X=xi@ch; Y=ch[0]*xi[1]-ch[1]*xi[0]; s=np.sqrt(1-em**2); C=X/a+em; S=Y/(a*s); E=np.arctan2(S,C); N=a**3.5/np.sqrt(2)
    B1=(1+em**2/2)*np.sin(2*E)/2-em/6*(1-em**2/2)*np.sin(3*E)-2.5*em*(1-em**2/2)*np.sin(E); B2=2*s*(-(1+em**2)*np.cos(2*E)/4+em*np.cos(E)+em/3*np.cos(E)**3); return N*B1,N*B2,em
rng=np.random.default_rng(1)
for essai in range(4):
    a=.51; em=rng.uniform(.35,.5); c=np.sqrt(2*a*(1-em**2)); om=rng.uniform(0,2*np.pi); E=rng.uniform(0,2*np.pi); n=np.sqrt(2/a**3); s=np.sqrt(1-em**2)
    rot=np.array([[np.cos(om),-np.sin(om)],[np.sin(om),np.cos(om)]]); xi=rot@np.array([a*(np.cos(E)-em),a*s*np.sin(E)]); ed=n/(1-em*np.cos(E)); xip=rot@np.array([-a*np.sin(E),a*s*np.cos(E)])*ed
    R=25.; h=-.0005; co=-.75*c; Rp=np.sqrt(2*h+6/R-co**2/R**2); eta=np.array([R,0.]); etap=np.array([Rp,co/R])
    def fu(t,y): p,q=acc(y[:2],y[4:6]); return np.concatenate([y[2:4],p,y[6:8],q])
    T=600.; so=solve_ivp(fu,[0,T],np.concatenate([xi,xip,eta,etap]),method='DOP853',rtol=1e-12,atol=1e-13,dense_output=True)
    ts=np.linspace(0,T,600001); Y=so.sol(ts); cs=np.empty(len(ts)); sec=np.empty(len(ts)); Ph=np.empty(len(ts)); Rs=np.empty(len(ts)); osc=np.empty(len(ts))
    x=Y[0:2];xp=Y[2:4];et=Y[4:6];ep=Y[6:8]; r=np.hypot(*x);R_=np.hypot(*et);c_=x[0]*xp[1]-x[1]*xp[0];ex=xp[1]*c_/2-x[0]/r;ey=-xp[0]*c_/2-x[1]/r;emm=np.hypot(ex,ey);aa=-1/((xp**2).sum(0)/2-2/r)
    X=(x[0]*ex+x[1]*ey)/emm;Yy=(ex*x[1]-ey*x[0])/emm;ss=np.sqrt(1-emm**2);EE=np.arctan2(Yy/(aa*ss),X/aa+emm);N=aa**3.5/np.sqrt(2)
    B1=(1+emm**2/2)*np.sin(2*EE)/2-emm/6*(1-emm**2/2)*np.sin(3*EE)-2.5*emm*(1-emm**2/2)*np.sin(EE);B2=2*ss*(-(1+emm**2)*np.cos(2*EE)/4+emm*np.cos(EE)+emm/3*np.cos(EE)**3)
    nu=np.arctan2(et[1],et[0])-np.arctan2(ey,ex);Ph=N*(np.sin(2*nu)*B1-np.cos(2*nu)*B2);sec=2.5*aa**2*emm**2*np.sin(2*nu)
    phi=np.arctan2(et[1],et[0])-np.arctan2(x[1],x[0]);osc=r**2*np.sin(2*phi)
    # identite : osc = sec + dPhi/dt + O(1/R^3)
    d=np.gradient(Ph,ts); res=np.abs(osc-sec-d)[5:-5]; dt=ts[1]-ts[0]
    I=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2)*dt])
    print('essai %d : e %.3f ; residu de l identite max %.2e (x R^3 : %.2f) ; c(t)-c(0) max %.3e ; 3/2 int osc/R^3 : ecart %.1e ; partie seculaire seule : ecart %.2e ; Rmax %.1f'%(essai,em,res.max(),(res*R_[5:-5]**3).max(),np.abs(c_-c_[0]).max(),np.abs(c_-c_[0]-1.5*I(osc/R_**3)).max(),np.abs(c_-c_[0]-1.5*I(sec/R_**3)).max(),R_.max()))
