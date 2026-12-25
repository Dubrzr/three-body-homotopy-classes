// Trois corps egaux dans le plan, moment cinetique nul, energie -1, reduit a la forme du triangle et regularise.
// r12 = a1^2+a2^2, r13 = a1^2+a3^2, r23 = a2^2+a3^2 ; ak = 0 <=> le corps k est au milieu des deux autres (alignement).
// bk = impulsion conjuguee a ak. Temps : dt = r12 r13 r23 dtau.
// K = (1/8){ r12[(a2 b1-a1 b2)^2 + s b3^2] + r13[(a1 b3-a3 b1)^2 + s b2^2] + r23[(a3 b2-a2 b3)^2 + s b1^2] }
//     - (r13 r23 + r12 r23 + r12 r13) + r12 r13 r23 = 0,   s = a1^2+a2^2+a3^2.
#pragma once
#include "capd/capdlib.h"
#include <iostream>
#include <vector>
#include <string>
using namespace std; using namespace capd; using capd::autodiff::Node;
// variables : in = (a1,a2,a3,b1,b2,b3)
inline void champ(Node,Node in[],int,Node out[],int,Node[],int){
  Node a1=in[0],a2=in[1],a3=in[2],b1=in[3],b2=in[4],b3=in[5];
  Node A1=a1^2,A2=a2^2,A3=a3^2; Node r12=A1+A2,r13=A1+A3,r23=A2+A3,s=r12+A3;
  Node m3=a2*b1-a1*b2, m2=a1*b3-a3*b1, m1=a3*b2-a2*b3; Node B1=b1^2,B2=b2^2,B3=b3^2;
  // da/dtau = dK/db
  Node c12=0.25*(r12*m3), c13=0.25*(r13*m2), c23=0.25*(r23*m1);
  out[0]= a2*c12 - a3*c13 + 0.25*(r23*s)*b1;
  out[1]= a3*c23 - a1*c12 + 0.25*(r13*s)*b2;
  out[2]= a1*c13 - a2*c23 + 0.25*(r12*s)*b3;
  // crochets
  Node k3=0.125*((m3^2)+s*B3), k2=0.125*((m2^2)+s*B2), k1=0.125*((m1^2)+s*B1);
  Node S=0.125*(r12*B3+r13*B2+r23*B1);                                  // dK/ds explicite
  Node d12=k3-(r23+r13)+r13*r23, d13=k2-(r23+r12)+r12*r23, d23=k1-(r13+r12)+r12*r13;   // dK/dr explicite
  // db/dtau = -dK/da ; dr12/da1=2a1 (r12,r13), ds/da1=2a1 ; dm3/da1=-b2, dm2/da1=b3 ; etc.
  out[3]= -(2*(a1*(d12+d13+S)) - b2*c12 + b3*c13);
  out[4]= -(2*(a2*(d12+d23+S)) + b1*c12 - b3*c23);
  out[5]= -(2*(a3*(d13+d23+S)) - b1*c13 + b2*c23);
}
// observables : 0 = K ; 1..3 = da1,da2,da3 ; 4..6 = r12,r13,r23 ; 7 = dt/dtau
inline void obs(Node,Node in[],int,Node out[],int,Node[],int){
  Node a1=in[0],a2=in[1],a3=in[2],b1=in[3],b2=in[4],b3=in[5];
  Node A1=a1^2,A2=a2^2,A3=a3^2; Node r12=A1+A2,r13=A1+A3,r23=A2+A3,s=r12+A3;
  Node m3=a2*b1-a1*b2, m2=a1*b3-a3*b1, m1=a3*b2-a2*b3; Node B1=b1^2,B2=b2^2,B3=b3^2;
  Node k3=0.125*((m3^2)+s*B3), k2=0.125*((m2^2)+s*B2), k1=0.125*((m1^2)+s*B1);
  out[0]=r12*k3+r13*k2+r23*k1-(r13*r23+r12*r23+r12*r13)+r12*r13*r23;
  Node c12=0.25*(r12*m3), c13=0.25*(r13*m2), c23=0.25*(r23*m1);
  out[1]= a2*c12 - a3*c13 + 0.25*(r23*s)*b1;
  out[2]= a3*c23 - a1*c12 + 0.25*(r13*s)*b2;
  out[3]= a1*c13 - a2*c23 + 0.25*(r12*s)*b3;
  out[4]=r12;out[5]=r13;out[6]=r23;out[7]=r12*r13*r23;
}
