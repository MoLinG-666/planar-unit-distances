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
sigma = TEN**-42
L = 2*10**33
B = q('3.02')
r = 500000
tau = Q(1,8000)
s = 230

group = "§2 选图"
check(2**233 < 8**100, '初始比值')
check(Q(1,2)**(24*17) <= Q(1,16)**100 and 3*17 == 51, 's 下界')
check(24*33 < 8*100, 's 的 0.33 次幂')
check(200000-190000>=4 and 10**4 >= 2**11, '圆心最小度')
check(10**12 >= 2**35 and Q(99,100)*20000000>12, '点最小度和边数')
check(pow33_lt(1/(1-rho), q('1.01')), '(2)')
check(1+2/((1-rho)*gamma) <= 8*(1-2*eta), '(3)')
check(1-q('.2')/(1-rho)>q('.799') and pow33_lt(Q(1,2),q('.796')),'(3a) 超半数')
check((1+2*q('.796')/((1-rho)*q('.408')))/(1-2*eta) < 5, '(3a) 错过')
check(1+q('.796')/((1-rho)*q('.408'))+5*eta < 3,'(3a) 方差')
check(10**4>256 and q('.001')*20000000>4, '(3b) 相对规模')

group = "§3 网格与窗口"
pi0 = q('3.14')
check(16*(Q(1,5)-Q(1,3*5**3))-4*Q(1,239) > pi0, '圆周率下界')
check(exp_lower(q('1.39'),12)>4, 'log 4 上界')
check(exp_lower(1,8)+Q(10,9*factorial(9)) < q('2.72'), 'e 上界')
check(q('2.72')**3<32, 'X4 条件均值下界')
check(q('2.72')**2<Q(3,2)**5, 'g0 下界')
check(exp_lower(q('1.75'),10)**2>32, 'X 上界')
check(2 < (q('.54')*Q(8,3))**2, '负尾')
check((Q(12,8)-Q(9,128))/pi0 < q('.46'), 'X 负部')
check(2*q('.54')+q('1.75')*q('.46')<q('1.9'), 'X 二次矩')
eminus100=1/exp_lower(100,150)
check(q('1.08')*eminus100 < q('.32')*sigma, '(9)')
check(4*(1+4)<=20 and 10/(1-rho)<q('10.01'), '(11) 选择权重')
s0=q('10.01')*tau
check(pow33_lt(s0,q('.111')), '(11) 小幂一')
check((1-rho)*(q('1.33')*(1-s0)-q('.111'))>q('1.21'), '(11) 割一')
check(q('1.25')/q('1.21')<q('1.034'), '(11) 反解一')
s0=q('1.034')*tau
check(pow33_lt(s0,q('.053')), '(11) 小幂二')
check((1-rho)*(q('1.33')*(1-s0)-q('.053'))>q('1.275'), '(11) 割二')
check(1/q('1.275')<q('.786') and pow133_lt(q('.786'),q('.74')), '(11) 反解二')
check((10*eta/q('.01'))**100<sigma**33, '(11) 有限度代价')
check(pow33_lt(tau,q('.039')/q('.75')),'(12) R')
check(pow33_lt(sigma,q('1.4')*TEN**-14) and q('.75')*q('1.4')*TEN**-14+80*sigma < TEN**-13, '(12) F')
check(s+1400*sigma<240,'(7) 大窗')

group = "§4–6 路径和编码"
check(exp_lower(q('.7'),10)>2 and 2*q('.7')<q('1.5'), '(13) 指数误差')
check(q('.54')*eminus100 + (6+q('1.9'))*tau/600 < q('8.25')*tau/600, '(13) 平均')
check((eta+TEN**-100)*(3/sigma+16)<TEN**-50, '(16) 重复')
check(8*TEN**-13+TEN**-50 < TEN**-12,'(16) 远尾')
check(5*(s+q('1.84'))+4*6*q('.7')<=5*240, '(18) 覆盖')
check(4/sigma < TEN**44, '(19) 逐点')
check(q('1.001')**2<q('1.02'), '(23) 取整')
params=[
    ("甲",Q(1,80),84,['2.5','7','3.2'],['33','8','66'],
     ['8.86','16.02','31.05'],['.371','.638','1.299'],q('.11'),q('.021')),
    ("乙",tau,8000,['1.3','16','1.65'],['24','1.25','470'],
     ['12.28','101.03','421.95'],['.511','4.081','17.372'],q('.005'),q('.193'))]
for case,tr,T,ts,hs,ws,vs,ls,energy in params:
    group = "§4–6 "+case
    check(s/tr+1400<=240*T,'(7) 小窗')
    exponent=3
    w=[]; v=[]
    for a,D,t0,h0,wm,vm in zip([12,5,T],[4,T+4,9],ts,hs,ws,vs):
        t=q(t0)*TEN**12; h=q(h0)*TEN**6
        check(t.denominator==h.denominator==1 and min(t,h)>0,'整参数')
        check(eta*t+q('1.01')<q('1.02'), '(22) 余量')
        check(100*t**3+1<10**100 and 100<20000000*q('.009'),'方向清单')
        exponent+=q('1.03')*t*t*h
        w.append(q(wm)*TEN**-6);v.append(q(vm)*TEN**-6)
        check(root_lt(4*q('1.02')*a*D/t,w[-1]),'(28) 配对')
        check(q('1.02')*a*(2/t+1/h) < v[-1], '(24) 方差')
    check(exponent<q('1.7')*TEN**33 and q('1.7')*TEN**33+4<L-1,'分组数')
    check((Q(33,600)+8)*tr+(w[0]+v[0]+TEN**-12)*240<ls, '(26) 外侧得分')
    check(ls+4*(s+q('1.84'))<4*240, '(27) 少数二次矩')
    check(Q(6,5)*(Q(33,600)*tr+(TEN**-12+sum(w)+6*sum(v))*240)<energy, '(28) 能量')
group="§7 无穷处"
en = 1/exp_lower(90,130)
check(2*(4*10**5*en**2+2*10**6*en)<TEN**-30, '(A1) 截断')
check(12*32*31/(2*pi0)<10**5, '球面拉普拉斯')
check(Q(323051315641,11812500000)<q('27.4'),'能量界')
check(root_lt(q('27.4')*q('.021'),q('.995')-q('13.6')/80-2*TEN**-30), '(29) 排除甲')
group="§8 有序三元组"
check(2*70/exp_lower(20,50)<4*TEN**-7,'(31) 尺度截断')
check(q('1.25')*2*4*TEN**-7==TEN**-6 and 160*tau+TEN**-6==q('.020001'), '(32) 端点')
n=64
V=[0]*(n+1)
for i in range(n):
    for j in range(i+1,n):
        a,b=2*i+1,2*j+1
        den=2*n+a-b
        rr=min(j-1,max(i,(4*n*a+(a+b)*den)//(8*den)))
        for h in range(i+1,j+1):
            V[h]+=j-i-1-abs(h-1-rr)
check(min(100*V[h]-35*h*(n-h)*(n-2) for h in range(1,n))==2090, '(32b) 64 项系数')
# 逐个三元组直接给相应间距作标记，交叉核对公式。
V2=[0]*(n+1)
for i in range(n):
    for j in range(i+1,n):
        a,b=2*i+1,2*j+1
        den=2*n+a-b
        rr=min(j-1,max(i,(4*n*a+(a+b)*den)//(8*den)))
        for k in range(i+1,j):
            first,last=(k,j) if k<=rr else (i,k)
            for h in range(first+1,last+1):
                V2[h]+=1
check(V==V2 and 3*comb(n,3)==(n-2)*comb(n,2),'(32b) 直接计数')
d=q('4.7')
R=q('.35')*d
K=2*R*(q('1.25')*q('.193')+q('.020001'))
check(root_lt(K,q('1.25')*R),'(32c) 导数')
check(root_lt(K,R-q('.7')),'(32c) 上端')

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
check(26*d+7*q('.005')+40*q('.92')<160 and s-160==70,'(37) 中央质量')
group="§10 势差和截断"
ir=4*tau
cr=q('.039')
check(s+2*(cr*s+80*tau)+ir<2*s, '(38)')
b0=q('3.271')
check(q('8.25')*tau/600+ir/2+d/2+q('.92')<b0,'(40)')
check(pow33_lt(4*TEN**-16,(TEN**-5-eta)/q('1.01')), '高层小集')
check(q('1.05')*4+4==q('8.2') and Q(1,2)+2+q('1.05')*2==q('4.6'), '误差汇总')
check((q('.5')-q('8.2')*cr)*70-q('8.2')*80*tau-q('4.6')*ir-
      (q('1.5')*b0+q('1.05')*d)-(TEN**-98+q('.00004'))*s>q('2.5'),'截断后均值')
check((q('.007')+TEN**16*TEN**-19)*s<q('2.5'), '大势差路径质量')
check(TEN**-19/(TEN**19+1)>TEN**-40 and q('.006')*s>q('.85'), '(44)')
group="§11–13 代数和分割"
D = 2*r*2**r
check(2**1000<10**302 and D<10**152000 and 2*D+2*D**2+(1+8*D)*r+r<10**304002, '(C2) 次数')
check(2*D*TEN**-190000+TEN**-1000<TEN**-40/4 and L>9+10*r+1 and 4*D**3<10**500000,'(C2) 参数')
check(Q(74,75)**40*Q(25,24)**13 < q('.994') and q('.994')**12500 < TEN**-30,'(D2) 二项式权重')
check((2*r+1)*(r+4)**2*TEN**-30<q('.001') and q('.325')*q('.999')>q('.324'),'(D2) 平均维数')
check(exp_lower(q('1.1'),10)>3 and q('1.1')/(4*q('.324'))<q('.85') and
       (1-q('.324'))/(2*q('.324'))<q('1.05'), '(D)')
check((10-4)**2 > 3**2*2,'分割次数')
check(L>B and (B-3)/(9*L-6*B)>TEN**-36 and B/3-1<1 and 9*L*TEN**-36==q('.018'), '指数')
for name,n in tests.items():
    print(f"{name}  {n} 项通过")
print(f"合计 {sum(tests.values())} 项通过。仅核对上述算术。")

