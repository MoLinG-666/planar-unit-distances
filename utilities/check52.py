"""平面单位距离研究稿。核对显式有理常数和若干整数恒等式。
只用 Python 标准库。无需网络。这里不以浮点数作判据。
脚本不能替代正文中对所有实参数以及图、数域、网格和矩阵的证明。
"""
from fractions import Fraction as Q
from math import comb, factorial
from collections import Counter

TEN = Q(10)
def q(x):
    if isinstance(x, float):
        raise TypeError("必须用精确有理数")
    return Q(x)

tests = Counter()
group = ""

def check(predicate, label):
    if not predicate:
        raise AssertionError(f"{group}，{label}")
    tests[group] += 1

def root_lt(a, b):
    return a >= 0 and b > 0 and a < b*b

def exp_lower(x, last):
    # 对 x > 0，在正项级数中舍去正尾。
    return sum(q(x)**i/factorial(i) for i in range(last+1))

gamma = q('.33')
def pow33_lt(x, y):
    return x >= 0 and y > 0 and x**33 < y**100
def pow133_lt(x, y):
    return x >= 0 and y > 0 and x**133 < y**100

eta = TEN**-990
rho = eta
tau = Q(1,40000)
sigma = TEN**-42
t = 2*10**18
l = 10**12
L = 21*10**48
B = q('3.02')
r = 1000

group = "§2 选图"
check(2**233 < 8**100, '初始比值')
check(Q(1,2)**(24*17) <= Q(1,16)**100 and 3*17 == 51, 's 下界')
check(24*33 < 8*100, 's 的 0.33 次幂')
check(10**10 >= 2**11, '圆心最小度')
check(10**99000 >= 2**35, '点最小度和边数')
check(pow33_lt(1/(1-rho), q('1.01')), '(2)')
check(1+2/((1-rho)*gamma) <= 8*(1-2*eta), '(3)')

group = "§3 网格与窗口"
# 经典下界 3.14 < pi，可由 Machin 等式及 arctan 交错级数看出。
pi0 = q('3.14')
check(16*(Q(1,5)-Q(1,3*5**3))-4*Q(1,239) > pi0, '圆周率下界')
check(31/(32*pi0) < q('.31'), 'X 负部')
check(exp_lower(q('1.39'),12) > 4, 'log 4 上界')
check(exp_lower(1,8)+Q(10,9*factorial(9)) < q('2.72'), 'e 上界')
check(q('2.72')**3 < 32, 'log(4√2) 下界')
check(q('.39')+2*q('.31') < q('1.1'), 'X 绝对值')
check(exp_lower(100,150) > 1/(q('.6')*sigma), '(9)')
s0 = q('8.09')*tau
check(q('8.08')/(1-rho) < q('8.09'), '(11) 选择权重')
check(pow33_lt(s0, q('.061')), '(11) 小幂')
check((1-rho)*(q('1.33')*(1-s0)-q('.061')) >= q('1.265'), '(11) 割')
check(q('1.01')/q('1.265') < q('.8'), '(11) 反解')
check(pow133_lt(q('.8'), q('.744')), '(11) 凸幂')
check((q('8.08')*eta/q('.006'))**100 <= sigma**33, '(11) 有限度代价')
check(pow33_lt(sigma, q('1.4')*TEN**-14) and 2020*sigma < TEN**-13, '(12)')

group = "§4–6 两种路径和编码"
check(exp_lower(q('.7'), 10)>2 and 2*q('.7')+4*q('1.1')<6, '(13)')
check(1/exp_lower(100,150) + 12*tau <= q('12.5')*tau, '(13) 平均')
check((eta+TEN**-100)*(3/sigma+16)<TEN**-50, '(16) 重复')
check(8*q('2.2')+4*6*q('.7') <= 80, '(18)')
a0 = Q(32,512)+Q(8,10)+1
check(a0 == q('1.8625'), '(19)')
check(5/sigma < TEN**44, '(19) 逐点')
check((eta*t+q('1.01'))*a0 <= q('1.89'), '(22)')
check(100*t**3+1 < 10**100, '方向清单')
check(a0 < q('1.365')**2 and q('1.366')**2 < q('1.87'), '(23) 取整')
check(5*t*t*l+5 < L, '分组数')
v0=q('1.89')/t+q('1.87')/l
check(40010*v0<=q('7.5e-8'), '(24)')
check(4*q('.39')+60*tau<=q('1.562'), '(26) 常数')
check(root_lt(4*512*4*q('1.89')/t, TEN**-7-512*v0-8*TEN**-13-TEN**-50), '(26) 系数')
check(q('1.562')+4*q('2.2')<=10*(5-TEN**-7) and 4+TEN**-7<5, '(27)')
check(root_lt(q('1.89')/t*(512*4+10*40005+40000*13), q('9.34e-7')), '(28) 配对')
check(50*tau*Q(6,5)==q('.0015'), '(28) 常数')
check(Q(6,5)*(8*TEN**-13+TEN**-50+2*q('9.34e-7')+6*q('7.5e-8'))<q('2.8e-6'), '(28) 系数')

group = "§7 无穷处"
en = 1/exp_lower(90,130)
check(2*(4*10**5*en**2+2*10**6*en)<TEN**-30, '(A1) 截断')
check(Q(54,10)*Q(2,3)+2+Q(10**5,3)<4*10**4 and 12*4*10**4/(2*pi0)<10**5, '球面拉普拉斯')
b=q('.232')
check(Q(1,3)-b-2*b*b+Q(2,3)*b**3>0 and q('5.4')*b>q('1.25'), '径向下界')
check(27*9<4*64, '(A3) 端点')
# z(z+3)(z^2+2z+3) 的系数，升幂
def mul(f,g):
    return [sum(f[i]*g[j] for i in range(len(f)) for j in range(len(g)) if i+j==n)
            for n in range(len(f)+len(g)-1)]
p = mul([0,3,1],[3,2,1])
check([a-4*b for a,b in zip([64,32,0,0,0],p)] == [64,-4,-36,-20,-4], '(A3) 分界点')
check(root_lt((Q(8,9)+q('5.4')**2*Q(8,81))*q('.009'), Q(3,16)-q('.000021')-14*tau), '(A)')
s = 2600
e = q('3.4e-6')
ls = q('.000602')
check(q('.0015')+q('2.8e-6')*(s+10)<q('.009'), '(29) S')
check(q('.0015')+q('2.8e-6')*(s+10)<=s*e and q('1.562')+TEN**-7*(s+10)<=s*ls, '(29) 误差')

group = "§8 比特"
d=q('.0145')
w=q('.0054')
check(root_lt(8*(d+q('.62')/s)*e,(w-ls)/3-q('2.48')/s), '(32) F')
check(2*(e+q('4.54')/s+w)<d, '(32) G')

group = "§9 分布"
check(pow33_lt(Q(1,2),q('.8')), '半点')
check(q('.94')**33<q('.14'), '(36) 下界')
polynomial = [q('.14'),-1,0,q('8.46')*q('1.2')**2,-2*q('8.46')*q('1.2'),q('8.46')]
for a,b,expected in [(q('.14'),q('.22'),[26,18,12,8,6,6]),(q('.22'),q('.8'),[6,6,109,283,249,33])]:
    z=[sum(comb(k,j)*polynomial[k]*a**(k-j)*(b-a)**j for k in range(j,6)) for j in range(6)]
    h=[sum(Q(comb(i,j),comb(5,j))*z[j] for j in range(i+1)) for i in range(6)]
    check([int(1000*x//1) for x in h]==expected and min(h)>0, '(36) Bernstein 系数')
check((1-rho)**2*q('.359')/9>q('.199')**2 and 2*q('.359')-q('.199')>0, '小类斜率准备')
check(root_lt(2,2-q('.2')/q('.359')) and q('2.55')*q('.199')>q('.5'), '小类斜率')
check(pow133_lt(q('.4'),q('.2959')) and pow133_lt(q('.6'),q('.5071')), 'g(.4) 下界')
check(q('2.55')*(1-rho)*q('.197')>q('.5'), '大类靠近半点')
check((1+q('.296')/q('.197')/(1-rho))/(1-eta)<q('2.55'), '大类其余部分')
check(q('2.55')**2<7 and q('10.2')+1<12, '(33)')
check(19*d+7*w+26*q('2.2')/s<q('.34'), '(37)')

group = "§10 高度和截断"
ir=TEN**-7
cr=q('.023')
check(5*tau<ir*s, '外窗误差')
check(pow33_lt(tau,(cr-2020*tau/s)/q('.75')), '外窗双漏')
check(1+2*cr+ir<2, '(38)')
check(d+4*cr+2*ir<q('.107'), '(39)')
b0=q('.0077')
check((q('12.5')*tau+q('.39')+q('.62'))/s+ir/2+d/2<b0,'(40)')
aq=q('.303')
check((q('.66')-ir-b0-2*cr-2*TEN**-100)/2>aq,'(41)')
check(aq-2*cr-ir-b0-2*eta>q('.2492'), '(43)')
check(pow33_lt(4*TEN**-16,(TEN**-5-eta)/q('1.01')), '高层小集')
check(q('.2492')-q('.00004')-2*q('.107')>q('.035'), '截断后均值')
check(q('.01')+TEN**16*TEN**-18<q('.035'), '高路径质量')
check(TEN**-18/(5*TEN**18+1)>TEN**-40 and q('.008')*s>q('2.2'), '(44)')

group = "§11–13 代数和分割"
D = 2*r*2**r
check(D<10**305 and 2*D+2*D**2+(1+8*D)*r+r<10**612, '(C2) 次数')
check(2*D*eta+10**612*TEN**-100000<TEN**-40/4 and L>9+10*r+1 and 4*D**3<10**100000,'(C2) 参数')
N = sum(comb(r,2*h)*comb(2*h,h) for h in range(501))
def A(i):
    return comb(r,i)*2**(r-i-2)*(r-i+1)*(r-i+4)
check(N>2*10**475 and A(250)<41*10**472 and A(250)<q('.33')**2*N, '(D2) 整数界')
check(all(A(i-1)<q('.67')*A(i) for i in range(1,251)), '(D2) 比值')
check(sum((251-i)*A(i) for i in range(251))<N,'(D2) 加权总和')
check(exp_lower(q('1.1'),10)>3 and 1000*q('1.1')/500==q('2.2'), '(D)')
check((10-4)**2 > 3**2*2,'分割次数')
check(L>B and (B-3)/(9*L-6*B)>TEN**-52 and B/3-1<1, '指数')
for name,n in tests.items():
    print(f"{name}  {n} 项通过")
print(f"合计 {sum(tests.values())} 项通过。仅核对上述算术。")
