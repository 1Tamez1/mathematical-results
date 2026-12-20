# Exact rational checks of the scalar inequalities used with the curvature bound.
from fractions import Fraction as F
a=F(1,5);b=1+a
V=[F(19,10),F(7,5)];U=[F(19,35),F(7,5)]
R=[-4*a*a*v+b*a*u for v,u in zip(V,U)]
W=[];N=[];B=[]
for i,j in [(0,0),(0,1),(1,1)]:
 p=4*a*V[i]*V[j];q=a*U[i]*U[j];w=a*a*p+b*b*q
 W.append(w);N.append((a*p+b*q)/w);B.append(p*q/w-F(23,25))
g=1-R[0]**2/W[0]-2*R[1]**2/W[2]
t=F(152,875)*F(19,21)
c=B[0]-R[0]*t/W[0]
C=B[0]+t*(2*N[0]-F(45,19))-t*t/W[0]
print(W,N,B,g,c,C)
print('axis radial reduced',C-c*c/g,'axis single transverse',B[2]-B[2]**2/g)
assert (c*c+2*B[2]**2)<min(F('.015')*g,(F('.15')*g)**2)
assert g*min(W)>F('.16') and C-F('.135')*5/8>B[2]
assert F('.95')**2*F('2.24')**2*F('1.05')<5
assert (F(5,6)*F(3,4)**4/F(9,4)**2)**2*F(3,4)<F('.05')**2
d=F('.001')
assert (1+d)**3<F('1.0057')**5*(1-d)**25
assert (1-d)**3>F('.9943')**5*(1+d)**25
assert F('.9964')*(1-F('1.582')*d/(1-d))**2>F('.993')
assert F('1.42')/F('.029')*(106+3*F('1.08'))**2<600000
assert F('1.42')**2*81*3*F('1.08')**4<900
assert F('1.3')**6/F('.029')**2<5800 and F('.8')**2*5800*F('3.021')<106**2
assert F('.093')*F('.08')-F('.9')*F('.00061')-F('.0004501')>F('.006')
assert F('7.72e-13')**2/F('.012')<F('5e-23')
assert F('4.85e-10')/F('2.4')+F('5e-23')<F('2.03e-10')
assert F('2.03e-10')*F('2.51')/25<F('2.1e-11')
print('passed')
