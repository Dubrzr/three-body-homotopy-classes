# le champ ecrit a la main est-il bien celui de K ? (calcul formel exact)
import sympy as sp
a1,a2,a3,b1,b2,b3=sp.symbols('a1 a2 a3 b1 b2 b3')
r12=a1**2+a2**2;r13=a1**2+a3**2;r23=a2**2+a3**2;s=a1**2+a2**2+a3**2
m3=a2*b1-a1*b2;m2=a1*b3-a3*b1;m1=a3*b2-a2*b3
K=sp.Rational(1,8)*(r12*(m3**2+s*b3**2)+r13*(m2**2+s*b2**2)+r23*(m1**2+s*b1**2))-(r13*r23+r12*r23+r12*r13)+r12*r13*r23
q=sp.Rational(1,4);e=sp.Rational(1,8)
c12=q*r12*m3;c13=q*r13*m2;c23=q*r23*m1
o=[a2*c12-a3*c13+q*r23*s*b1,a3*c23-a1*c12+q*r13*s*b2,a1*c13-a2*c23+q*r12*s*b3]
k3=e*(m3**2+s*b3**2);k2=e*(m2**2+s*b2**2);k1=e*(m1**2+s*b1**2);S=e*(r12*b3**2+r13*b2**2+r23*b1**2)
d12=k3-(r23+r13)+r13*r23;d13=k2-(r23+r12)+r12*r23;d23=k1-(r13+r12)+r12*r13
o+=[-(2*a1*(d12+d13+S)-b2*c12+b3*c13),-(2*a2*(d12+d23+S)+b1*c12-b3*c23),-(2*a3*(d13+d23+S)-b1*c13+b2*c23)]
v=[sp.diff(K,b1),sp.diff(K,b2),sp.diff(K,b3),-sp.diff(K,a1),-sp.diff(K,a2),-sp.diff(K,a3)]
print([sp.expand(x-y) for x,y in zip(o,v)])
# formule des impulsions : |p3|^2 = [ (a2 b1-a1 b2)^2 + s b3^2 ]/(4 r13 r23), verifiee sur un triangle quelconque avec Pk = wk/tk
