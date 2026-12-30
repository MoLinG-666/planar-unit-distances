from pathlib import Path
def read(n):
    return (Path('baseNext')/('%02d.md'%n)).read_text()
def save(n,s):
    (Path('baseNext')/('%02d.md'%n)).write_text(s.rstrip()+'\n')
def sub(s,a,b):
    assert a in s,a
    return s.replace(a,b)
s=read(5)
s=sub(s,r'$4e^{a-s}$ 和 $4e^{s-a}$',r'$g_0e^{a-s}$ 和 $g_0e^{s-a}$')
s=sub(s,'的分位数。\n###','的分位数。\n\n###')
s+=r"""
### 7.6 排除甲

若 $S\le230$，则由 (28) 有 $\mathcal E_\infty\le.021$。可是 $\sqrt{27.4\cdot .021}+13.6/80+2\cdot10^{-30}<.995$，与 (A) 矛盾。因此以下只需处理乙。为方便统一比较，写

$$
S>230,\quad s_1=S/230>1,\quad
\mathcal E+\Delta_1+\Delta_2\le .193s_1,\quad L_s\le.005s_1.
\tag{29}
$$
"""
save(5,s)
s=read(6)
s=sub(s,r'\frac{d_i}{4}',r'.35d_i')
s=sub(s,r'2.35d_i',r'2\cdot .35d_i')
s=sub(s,r'J=[4e^{-r},4e^{-l}]',r'J=[g_0e^{-r},g_0e^{-l}]')
s=sub(s,r'误差至多 $4e^{-20}$。故 $R\le\sqrt{Q_J(\lambda)R}+68e^{-20}$',r"并对 $L'\ge g_0e^{-l}$ 积分，误差至多 $(16/g_0)e^{-20}\le6e^{-20}$。故 $R\le\sqrt{Q_J(\lambda)R}+70e^{-20}$")
s=sub(s,'这里的概率均只对各自的第二次抽取求取，','这里的概率均只对各自的第二次抽取求取，')
s=sub(s,'分组和窗口取平均','分组取平均')
s=s[:s.index('它至少等于极差的一半。')]+r"""下面证明比直接用极差的一半稍强的估计，

$$
R_i\ge .35d_i .
\tag{32b}
$$

为此固定中间圆心或组及地方，对同一截断阶作 $n_0=64$ 次独立抽取，排序得 $x_0\le \cdots\le x_{63}$。记样本内各三元组中相邻间距的较大者之和为 $M_3$，各无序对绝对差之和为 $M_2$。对每一对端点 $i'<j$，指定一个整数 $i'\le r_{i'j}<j$。对于 $i'<k'<j$，当 $k'\le r_{i'j}$ 时用 $x_j-x_{k'}$ 下界较大间距，否则用 $x_{k'}-x_{i'}$。对每个 $i'<h\le j$，这样选取的间距中包含 $x_h-x_{h-1}$ 的共有

$$
j-i'-1-|h-1-r_{i'j}|
$$

个，因为没有包含它的正是截断位置 $r_{i'j}$ 与 $h-1$ 之间的那些中间下标。对端点求和，设所得系数为 $V_h$。$M_2$ 中该间距的系数为 $h(n_0-h)$。下面的整数运算给出所需的 $r_{i'j}$ 以及所有系数的检验，可直接用 Python 3 复算。

~~~python
n = 64
V = [0]*(n+1)
for i in range(n):
    for j in range(i+1,n):
        a,b = 2*i+1,2*j+1
        d = 2*n+a-b
        r = min(j-1,max(i,(4*n*a+(a+b)*d)//(8*d)))
        for h in range(i+1,j+1):
            V[h] += j-i-1-abs(h-1-r)
assert min(100*V[h]-35*h*(n-h)*(n-2) for h in range(1,n)) == 2090
~~~

故逐样本有 $M_3\ge .35(n_0-2) M_2$，排序时遇到相等值不改变结论。取期望并用 $3\binom{n_0}3=(n_0-2)\binom{n_0}2$，得三次独立抽取的较大间距期望的三分之一至少为两次抽取绝对差均值的 $.35$ 倍。最后用 $\int_{\mathcal C}|Y_e-Y_{e'}|=\sum_v\alpha_v|a^*-b^*|$ 并取平均即为 (32b)。

"""+s[s.index('另一方面，把 $X-Y$'):]
s=sub(s,r'较小的 $d_i/4$',r'较小的 $.35d_i$')
s+=r"""
### 8.4 合并误差

写 $x=\mathcal E_{\mathcal C}/s_1\in[0,.193]$，则 $\Delta_{3-i}/s_1\le .193-x$。由 (30) 及 $s_1>1$，$R=.35d_i/s_1$ 满足

$$
R\le \sqrt{2R(1.25x+.020001)}+.193-x+.7.
$$

取 $R'= .35\cdot4.7$。在 $R=R'$ 时右侧关于 $x$ 递增，因根号项的导数在 $x=.193$ 时仍大于一。取右端点后，上式右侧严格小于 $R'$。右侧除以 $R$ 对正 $R$ 递减，所以

$$
d_*<4.7s_1 .
\tag{32c}
$$
"""
save(6,s)
s=read(7)
s=sub(s,r'在中央的单个网格上，以 $Z_1$',r'在中央的单个网格上，写 $\delta_0=\mathbb E_\omega \lambda_e^{\mathrm{loss}}$，以 $Z_1$')
s=sub(s,r'\iota',r'\delta_0')
s=sub(s,r'预测错误或 $\xi_e=1$ 的边称为坏边。预测错误概率至多 $D_1$，仍由 $b_0\le2b_0(1-b_0)$，',r'预测错误或 $\lambda_e^{\mathrm{loss}}=1$ 的边称为坏边。给定圆心，若较少比特占比为 $b_0\le1/2$，则 $b_0\le2b_0(1-b_0)$，平均后预测错误概率至多 $D_1$，')
s=s[:s.index('若两条边均符合')]+r"""在任一种路径中，若两条边比特相同，且均保有所需的相等关系，则外侧在相应坐标上相等。因此外侧两标签同时不同的概率至多为 $D_i+2\delta_0$。$\Phi$ 是双重相等指标减去双重不同指标，第二种路径的双重相等指标非负，故由 $L_s$ 的定义和 (8)，

$$
\int_{\mathcal C} Z_1\le L_s+d_1+d_2+4\cdot.92 .
$$

代入 (33)，由 (8)、(29)、(32c) 得

$$
S_{\mathcal C}\le26d_*+7L_s+40\cdot .92<160s_1,
\qquad S_{\mathcal R}>70s_1 .
\tag{37}
$$
"""
save(7,s)

