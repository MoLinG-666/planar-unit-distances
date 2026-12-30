from pathlib import Path
def read(n):
    return (Path('baseNext')/('%02d.md'%n)).read_text()
def save(n,s):
    (Path('baseNext')/('%02d.md'%n)).write_text(s.rstrip()+'\n')
def sub(s,a,b):
    assert a in s,a
    return s.replace(a,b)
s=read(8)
s=sub(s,'由 (9)、(12)、(29)，$I_{\\mathcal R}\\le10^{-7}S$，$c_{\\mathcal R}\\le.023S$。',r'由 (9)、(12)、(29)，$I_{\mathcal R}\le4\tau$，$c_{\mathcal R}\le.039S_{\mathcal R}+80\tau$。')
s=sub(s,'定义\n\n$$\nE_{pr}',r"""定义

$$
T_{pr}=\frac12\sum_v\alpha_v|U_{p,v}-U_{r,v}|,\qquad
E_{pr}""")
s=sub(s,r'<.107 S.',r'.')
s=sub(s,'两侧质量及每条路径的高度下界','两侧质量及每条路径的势差下界')
s=sub(s,r"K(e)+K(e')+2\beta_0+",r"K(e)+K(e')+")
s=sub(s,r"$2\beta_0+(F_e+F_{e'})/2$",r"$(F_e+F_{e'})/2$")
s=sub(s,'(13) 和 (32)，','(13) 和 (32c)，')
s=sub(s,r'\mathbb E_i B_0\le12.5\tau+.39+I_{\mathcal R}/2+d_*/2+.62\le.0077S.',r'\mathbb E_i B_0\le8.25\tau/600+I_{\mathcal R}/2+d_*/2+.92\le3.271s_1.')
s=s[:s.index('在第二种路径中')]+r"""在第二种路径中，取 $\widetilde B=B_0$，唯独端点重复时改为 $H_p$，此处 $p$ 是中间点。两端互异时用 $b_{qq'}\le I_q+I_{q'}$，重复时用 $b_{pq}\le I_p+I_q$，总有

$$
\widetilde B\ge \tfrac12\int_{\mathcal R}(b_{pq}+b_{pq'})-H_q-H_{q'} .
$$

重复时的额外代价期望至多 $(J/d_P)A_P$，故

$$
A_Q\ge\frac{S_{\mathcal R}-I_{\mathcal R}-3.271s_1-(J/d_P)A_P}{2}.
\tag{41}
$$

"""+s[s.index('回到第一种路径。'):]
s=s[:s.index('在尾部积分后用')]+r"""在尾部积分，并用 (40) 之前的逐路径估计。对异端点路径令

$$
\begin{aligned}
Y_0&=H_q-C_e-C_{e'}-(F_e+F_{e'})/2-B_0,\\
Y_1&=Y_0-C_e-C_{e'}-(F_e+F_{e'})/2.
\end{aligned}
$$

对重复路径置 $Y_0=Y_1=0$。由刚才的计算、$B_0\ge0$，以及对 (14) 积分所得的 $B_0$ 下界，同时有

$$
Y_0\le\tfrac12\int_{\mathcal R}|Y_e-Y_{e'}|,\qquad
Y_0\le H_q,\qquad
Y_0\le(H_p+H_r)/2 .
\tag{42}
$$

再用 (39) 的逐地方估计，只取尾部。对每个地方，两个阶跃之差不变号，因此其在尾部的积分取绝对值，等于绝对值在尾部的积分，即使尾部不连通也成立。由反三角不等式，

$$
T_{pr}\ge\tfrac12\int_{\mathcal R}|Y_e-Y_{e'}|
-C_e-C_{e'}-(F_e+F_{e'})/2\ge Y_1
$$

在两端互异时成立。重复路径上 $T_{pr}=Y_1=0$。由 (40)，重复路径上扣掉的 $H_q$ 的均值至多为 $\eta A_Q$，故

$$
\mathbb E_1 Y_1\ge A_Q-4c_{\mathcal R}-2I_{\mathcal R}-3.271s_1-\eta A_Q .
\tag{43}
$$

### 10.3 截断势差，取得正质量

"""+s[s.index('这里要排除均值'):]
s=sub(s,r'h_c=\min(h(\lambda),M)',r'T_c=\min(T_{pr},M)')
s=s[:s.index('这里不需要点和圆心独立。')]+r"""这里不需要点和圆心独立。因 $T_c\ge Y_1-(Y_0-M)_+$，由 (39)、(41)、(43)，

$$
\begin{aligned}
\mathbb E_1(T_c-1.05 E_{pr})
\ \ge\ & .5 S_{\mathcal R}-8.2c_{\mathcal R}-4.6I_{\mathcal R}\\
&-(1.5\cdot3.271+1.05\cdot4.7)s_1
-\tfrac12(J/d_P)A_P-\eta A_Q-.00004 S\\
>\ &2.5s_1.
\end{aligned}
$$

最后一步使用 (12)、(37)、(38)。具体地，$.5-8.2\cdot .039=.1802$，$S_{\mathcal R}>70s_1$，常数损失至多 $8.2\cdot80\tau+4.6\cdot4\tau$。重复项之和小于 $10^{-98}S$。

该随机变量至多为 $10^{16}S$，所以它至少为 $.007S$ 的概率大于 $10^{-19}$，否则其均值至多为 $.008S<2.5s_1$。这些路径必有互异端点。把 $T_c\in[0,M]$ 按宽度 $.001S$ 分箱，采用左闭右开区间，末端 $M$ 可单列。至多 $10^{19}+1$ 箱中，存在左端点为 $bS$ 的一箱，其中满足上述条件的路径总概率至少为

$$
u_0=10^{-40}.
$$

把这些路径称为成功路径。统一有

$$
T_{pr}\ge bS,\qquad
E_{pr}\le E_0:=(b-.006)S/1.05,\qquad bS>.85+1.05E_0 .
\tag{44}
$$

其中 $b\ge .006$，末式用了 $.006S>.85$。
"""
save(8,s)
s=read(9)
s=sub(s,r'r=1000,\qquad D=2r\,2^r<10^{305}',r'r=500000,\qquad D=2r\,2^r<10^{152000}')
s=sub(s,'确实，$2D/d_Q<2\\cdot10^{-685}$。另两项之和至多 $10^{612}k^{4-L}$，因 $d_P\\ge N/k^4$。第二式由 $L>9+10r+1$，$k\\ge10^{100000}$ 立即得到。',r'确实，$2^{100}<10^{31}$，更精确地 $2^{1000}<10^{302}$，故 $D<10^{152000}$。由 $d_Q\ge10^{190000}$，$2D/d_Q<2\cdot10^{-38000}$。另两项之和至多 $10^{304002}k^{4-L}$，因 $d_P\ge N/k^4$。第二式由 $L>9+10r+1$，$k\ge10^{20000000}$ 立即得到。')
save(9,s)
s=read(10)
s=sub(s,'同时估计多个高度','同时估计多个势差')
s=sub(s,'r=1000','r=500000')
s=sub(s,r'\min_{i,j}h(\lambda_{ij})\le 2.2+2E_0.',r'\min_{i,j}T_{ij}\le .85+1.05E_0,\qquad T_{ij}=\tfrac12\sum_v\alpha_v|U_{i,v}-V_{j,v}|.')
s=s[:s.index('对 $0\\le i\\le250$')]+r"""有 $N_*\ge3^r/(2r+1)$。确实，数字和的计数关于零对称，在非负半轴上不增。归纳时将序列 $c_j$ 换为 $c_{j-1}+c_j+c_{j+1}$，相邻差为 $c_{j-1}-c_{j+2}\ge0$（$j\ge0$），初始为空串。用 $L(b)\le2^b(r+4)^2$ 以及 $u=24/25$，有

$$
\frac{\sum_{m\le .325r}d_m}{N_*}
\le (2r+1)(r+4)^2\left(\frac{2+u}{3}\right)^r u^{-.325r}<.001 .
$$

第一步在二项式求和中每项乘以不小于一的 $u^{m-.325r}$。末步用整数比较 $(74/75)^{40}(25/24)^{13}<.994$，以及 $.994^{12500}<10^{-30}$。于是

$$
M:=\sum_m m d_m>.324rN_* .
\tag{D2}
$$

### 12.3 一个行列式中的全部独立选择

逐层扩张基，每层从 $|I|=m$ 的全正号向量中选 $d_m$ 个。得到一个 $N_*$ 阶方阵，每行带着固定的 $(i,I)$，同一个 $i$ 可以多次出现。对每个这样的行位置，任选符号 $\sigma\in\{-1,1\}^I$，将其行向量换成

$$
\left(\prod_{j\in I}\lambda_{ij}^{-\sigma_j}\right)Z(i,I,\sigma).
$$

由 (D1)，任意两种符号下的归一化行向量模 $W_{m-1}$ 都相等。可以从初始符号出发一次只改一个符号证明这一点。每次改动都是加上早先各层张成空间中的向量，各层商空间的基均未变，所以行列式为同一个非零值 $\Delta$。矩阵的元素都属于数域 $K$，复嵌入下得到的相等关系在 $K$ 中也成立。因此 $\sum_v\alpha_v\log|\Delta|_v=0$。

对每个地方 $v$，在每个行位置独立取 $\sigma_j$ 为 $U_{i,v}-V_{j,v}$ 的符号，零时任取。估计时把第 $a$ 列元素的模都乘以

$$
\exp\Big(\sum_j a_j V_{j,v}\Big).
$$

因 $\sum_{a\in\mathcal A}a_j=0$，这些正实数的乘积为一。在无穷处可以实际乘列，在有限处仅在每个非零排列乘积的估计中插入这些因子。由于 $\sum_j a_j=0$，每个非零元素经此调整的模的对数为

$$
\begin{aligned}
\sum_{j\notin I}a_j\log|\lambda_{ij}|_v+\sum_j a_j V_{j,v}
&=-\sum_{j\in I}\sigma_j(U_{i,v}-V_{j,v})+\sum_{j\notin I}a_j\epsilon_{ijv}\\
&\le-\sum_{j\in I}|U_{i,v}-V_{j,v}|+\sum_{j\notin I}|\epsilon_{ijv}|.
\end{aligned}
$$

在无穷处用 Hadamard 不等式，将每行的欧氏范数以上式对应的模上界乘 $\sqrt{N_*}$ 控制。在有限处用超度量不等式只需取最大的排列乘积。把所有地方的上界按 $\alpha_v$ 加总，无穷处的权重和为一，故

$$
2M\min_{i,j}T_{ij}\le \tfrac12 N_*\log N_*+(rN_*-M)E_0 .
$$

用 $N_*\le 3^r$、$\log3<1.1$ 及 (D2)，因 $1.1/(4\cdot.324)<.85$、$(1-.324)/(2\cdot.324)<1.05$ 得到 (D)。这与 (44) 对每一表项给出的严格下界矛盾。至此定理 2 得证。
"""
save(10,s)
s=read(11)
s=sub(s,'10^{-52}','10^{-36}')
s=sub(s,'.0189','.018')
s=sub(s,'部分算术可由附带的精确计算脚本复算。','四次检验的多项式证书由第 7.5 节的有限整数算法核验，附带两种独立实现。其他部分的显式常数与第 8.3 节的 64 项整数检验也附复算脚本。')
save(11,s)

