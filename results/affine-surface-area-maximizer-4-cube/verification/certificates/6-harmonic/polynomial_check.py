# Positivity of two explicit polynomials used in the harmonic comparison.
from fractions import Fraction as F
for x in range(7):
 t=F(11,10)+x
 m=(1+t)**2
 a=F(7,15)
 rhs=F('.0111')*(F('.91')*(t*t+2*t+F('1.74'))+F('.33'))+F('.001')*t*t
 p=4779800*x**3+23512740*x**2+26089206*x+2361877
 q=937580000*x**5+5084590000*x**4+48674527200*x**3+198340553760*x**2+203325168906*x+14481908397
 for i,k in enumerate([F('.035'),F(1,75)+(a*m/5/(1+a*m)-F(1,15))/(m-1)]):
  v=(k*(1+1/(1+t))*t*t-rhs)*(1+t)
  print(x,i,v*(1+a*m)/q if i else v/p)
