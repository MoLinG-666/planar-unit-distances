from pathlib import Path
base=Path('baseNext')
def read(n,ori='paper'):
 return Path(ori, f'{n:02}.md').read_text()
def settext(n,s):
 (base/f'{n:02}.md').write_text(s.strip()+'\n')
p=read(1)
p=p.replace('的一个显式上界','的一个显式上界（加强稿）').replace('10^{100000}',r'10^{20000000}').replace(r'21\cdot10^{48}',r'2\cdot10^{33}').replace(r'10^{-52}',r'10^{-36}')
p=p.replace('用凸投影和无偏编码控制分组误差，用球面上的光滑检验给出无穷处偏差，分别追踪两种路径的截断缺陷，','用三个独立的凸投影和无偏编码控制分组误差，用四次球面检验给出无穷处偏差，通过径向分布和有序三元组恢复比特变化，')
p=p.replace(r'\ge10^{990}',r'\ge10^{190000}')
p=p.replace('每个点的质量至多', '每个点的质量至多')
p=p.replace('### 2.2',r'''还有两个方便的估计。令 $\overline e=\mathbb E_\mu e(p)$ 是点侧标签的标准基向量 $e(p)$ 的均值。则

$$
\min(1,\ell)\le5\beta,\qquad
\mathbb E_\mu\|e(p)-\overline e\|^2\le6\beta .
\tag{3a}
$$

当 $\beta\ge .2$ 时，用方差至多一即可。否则上文中 $a^\gamma\ge1-\beta/(1-\rho)>.799$，而 $2^{-\gamma}<.796$，故 $a>1/2$。对该标签的补集，令 $s=1-a$。由 $g$ 的凹性，$g(s)\ge2g(1/2)s>.408s$ 对 $0<s\le1/2$ 成立。错过该标签的内部边质量至多 $s^{1+\gamma}+\eta$ 乘圆心侧漏标概率的相应加项，确切地写，若两侧错过它的总概率为 $d$，则

$$
\beta\ge(1-\rho)\cdot .408s,\qquad
d\le\beta+2\cdot .796s+2\eta d .
$$

故 $d\le5\beta$，而单独点侧错过的概率至多 $\beta+.796s+\eta d\le3\beta$。这也包括 $s=0$。用该标签的标准基向量代替均值只会增大均方距离，且两个不同标准基向量的平方距离为二，故 (3a) 成立。

### 2.2'''.replace('错过该标签的内部边质量至多 $s^{1+\\gamma}+\\eta$ 乘圆心侧漏标概率的相应加项，确切地写，若','由 (1)–(2)，若'))
p+=r'''

后文编码时还要用一个只依赖相对规模的估计。给定首点，第一种路径的任一指定异末点的条件概率至多为 $k^{1.021}/|P|$。事实上

$$
\frac{2|P|}{d_Pd_Q}\le
\frac{128 N^2m s_0^{1-2\gamma}}{H^2}
\le 256k^{1.02}\le k^{1.021}.
\tag{3b}
$$

这里用了 $|P|\le Ns_0$ 和 $H^2/m=Hh_0$。
'''
settext(1,p)
p=read(2)
p=p[:p.index('尤其 $S$')]+r'''尤其 $S$ 有限。固定

$$
\sigma=10^{-42},\qquad
R_0=240\max(1,S/230),\qquad
(\tau,T_0)=
\begin{cases}
(1/80,84)&S\le230,\\
(1/8000,8000)&S>230.
\end{cases}
$$

以下称两种选择分别为甲、乙。$S$ 在分组、取网格和选择窗口之前已经确定。

'''+p[p.index(r'对 $\theta=\tau'):]
p=p.replace('分别在无穷处向两端各加宽 $100$','在无穷处向两端各加宽 $100+t$，其中 $0\\le t\\le600$，在第 4 节按每个无穷处选择，同一地方两窗取相同的 $t$')
p=p.replace(r'S/\tau+200\le40000R_0',r'S/\tau+1400\le T_0R_0').replace(r'S/\sigma+200',r'S/\sigma+1400')
p=p.replace(r'4e^{-s},4e^s',r'g_0e^{-s},g_0e^s')
p=p.replace('各自均匀旋转','常数 $g_0$ 马上给出。网格各自均匀旋转')
p=p[:p.index('在无穷处，给定非零第一')] + r'''先以常数 $4$ 作网长系数，给定非零第一坐标距离 $e^{-u}$，同格概率为 $\Pr(s<u+X_4)$。给定非零第二坐标距离 $e^d$，同格概率为 $\Pr(s>d-X_4)$。若 $A\ge B'\ge0$ 是两个绝对方向余弦排好序后的值，则平移平均给出

$$
\Pr(X_4>x\mid A,B')=(1-Ae^x/4)_+(1-B'e^x/4)_+ .
$$

确实，每个坐标轴上同格的概率是投影距离占网长的比例从一中扣掉后取正部。旋转使方向分布一致。积分生存函数减去 $\mathbf 1_{x<0}$，令 $r=B'/A$，得

$$
\mathbb E[X_4\mid A,B']=\log4-1+\tfrac12\log(1+r^2)-r/2.
$$

导数是 $-(1-r)^2/(2(1+r^2))$，两端值在 $[0,.39)$。取 $g_0=4\exp(-\mathbb EX_4)$，则 $8/3<g_0\le4$。上述同格概率中的 $X_4$ 相应换成 $X=X_4-\mathbb E X_4$，生存函数中的 $4$ 换成 $g_0$。有 $\mathbb E X=0$，$X\le\log(4\sqrt2)<1.75$，且对 $x\ge0$ 有 $\Pr(X<-x)\le(\sqrt2/g_0)e^{-x}<.54e^{-x}$。用 $\mathbb E(A+B')=4/\pi$ 和 $\mathbb E(AB')=1/\pi$ 积分负尾，得

$$
\mathbb E X^-=\frac{4/g_0-1/(2g_0^2)}{\pi}<.46,\qquad
\mathbb E|X|<.92,\qquad
\mathbb E X^2\le2\cdot .54+1.75\cdot .46<1.9 .
$$

这里 $t^-=\max(0,-t)$，最后一式用了正负部一阶矩相等。由此对每条边

$$
\int \xi_e\le1.84,\quad
\int\Phi(e)^-\le\int\lambda^{\mathrm{loss}}_e\le.92,\quad
\int\Phi(e)=0.
\tag{8}
$$

第一式按两个标签的误差长度相加。第二式只计应相等而未相等的长度。末式计入两个有符号的误差。特别地，对每一条边，$\int_{\mathcal C}\Phi(e)\le F_e$，其中

$$
F_e=\int_{\mathcal R}\xi_e,\qquad
I_{\mathcal R}=\int_{\mathcal R}\iota\le4\tau,\quad
I_{\mathcal F}=\int_{\mathcal F}\iota\le4\sigma.
\tag{9}
$$

事实上在相应的未加宽区间内的边阶，窗口外的每个误差积分至多 $\mathbb E(-100-X)_+\le .54e^{-100}$，其余的边占比至多 $2\theta$，用 (8)。对两个 $\theta$ 都有 $3.68\theta+1.08e^{-100}<4\theta$。

'''+p[p.index('### 3.4'):]
p=p[:p.index('下列改进')] + r'''下列改进用在尾部。若 $f\le\theta$，$\theta=1/8000$ 或 $\sigma$，则

$$
j\le .75\,\theta^\gamma f+20\iota .
\tag{11}
$$

若 $\iota>.25 f$，由 $j\le\ell/2$ 得证。否则错过标签的两个顶点集的总选择权重 $s$ 由 (1) 至多为 $\ell/(1-\rho)\le10.01\theta$。用 (2) 以及 $(1-s)^\gamma\ge1-s$，

$$
f+\iota\ge (1-\rho)g(s)
\ge(1-\rho)s\big(1.33(1-s)-s^\gamma\big).
$$

先用 $s\le10.01/8000$，此时 $s^\gamma<.111$，右端至少为 $1.21s$。故 $s\le1.034\theta$。再代入得到 $s^\gamma<.053$，右端至少为 $1.275s$。因此 $s\le.786(f+\iota)$。由 (1)，

$$
j\le (.786 f)^{1+\gamma}+2\iota+10\eta f
\le .75\theta^\gamma f+20\iota.
$$

这里 $x^{1+\gamma}$ 在单位区间导数不超过二，$.786^{1.33}<.74$。包括 $f=0$ 的情形。积分得到

$$
c_{\mathcal R}\le .039 S_{\mathcal R}+80\tau\quad(\text{乙}),\qquad
c_{\mathcal F}\le10^{-13}R_0\quad(\text{甲、乙}).
\tag{12}
$$

''' +p[p.index('这里先固定网格'):]
settext(2,p)

p=read(3)
p=p.replace(r'12.5\tau',r'8.25\tau/600').replace(r'T-2\beta_0',r'T')
p=p[:p.index('在无穷处 $\\max')] + r'''下面的估计改为在无穷处选择窗口宽度。设 $a_1=\min(a,b)$，$a_2=\max(a,b)$，$g=a_2-a_1$，$z=(a_2-\max(u,d))_+$。则

$$
z\le 1.5 e^{-g} .
$$

若 $g\le\log 2$，由中点界 $z\le g/2$ 即可。否则用较长跳跃的长度减去较短跳跃的长度，得 $u\le a_1-\log(1-e^{-g})$。用和相同及 $-\log(1-h)\le 2(\log2)h$（$0\le h\le1/2$，凸性）即得上界。

$p_1,p_2$ 均不小于 $-z$。若 $p_1<0$，必须有 $a_1<r<a_2$，因为对固定和的一对数，右正部和在门槛落于原来两数以外时不可能再变小。若 $p_2<0$ 则相应有 $a_1<l<a_2$。从而

$$
-2\min(p_1,p_2)\le
3e^{-(a_2-r)}\mathbf1_{a_2>r}
+3e^{-(l-a_1)}\mathbf1_{a_1<l}.
$$

恢复位移时，外侧项由凸性和 $\mathbb E X=0$ 不增加贡献。入射项在阶为 $a$ 的边上至多需付

$$
\frac12\mathbb E\sum_{b'\in\{l,r\}}(|X|-|a-b'|)_+.
$$

这由对两个正部逐一代入 $a+X,a-X$ 并相加得到。令 $K_v(a)$ 为这一项加上 $3e^{-(a-r)}\mathbf1_{a>r}+3e^{-(l-a)}\mathbf1_{a<l}$。上面所有额外代价至多为 $K_v(a)+K_v(b)$。

令加宽量中的 $t$ 在 $[0,600]$ 上均匀抽取。若 $a$ 典型，$K_v(a)$ 至多为 $.54e^{-100}$。否则其对 $t$ 的平均至多为 $(3+1.9/2)/600$。确实，两个指数项至多有一个可能非零，指数积分至多一。两端点各自跑过的区间不相交，两个三角形项的积分和至多是底长 $2|X|$、高 $|X|$ 的三角形面积。典型以外的质量至多为 $2\tau$，故在每个无穷处都能先固定一个 $t$，使 $\mathbb E_\omega K_v(a_{e,v})\le8.25\tau/600$。此选择只看原边分布，独立于所有分组。定义 $K(e)$ 为这些 $K_v(a_{e,v})$ 在无穷处的加权和，便证明了 (13)。

''' +p[p.index('对任意两个顶点'):]
p=p.replace(r'令 $e_0$ 为多数坐标主标签的基向量',r'令 $e_0=\mathbb E_\mu e_+(p)$ 为多数坐标在点侧的均值')
p=p.replace(r'50\tau+',r'33\tau/600+').replace(r'4\beta_0+60\tau+',r'33\tau/600+8\tau+')
p=p.replace(r'$50\tau$',r'$33\tau/600$').replace(r'$4\beta_0+2I_{\mathcal R}$',r'$2I_{\mathcal R}$')
settext(3,p)

