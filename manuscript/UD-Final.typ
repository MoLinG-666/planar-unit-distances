#set document(title: "平面单位距离的一个显式上界", author: "研究稿")
#let ink = rgb("#172f42")
#let accent = rgb("#0b675e")
#let sans = ("Liberation Sans","Noto Sans CJK SC")
#set text(font: ("Libertinus Serif","Noto Serif CJK SC"), lang: "zh", size: 10.25pt,fill:rgb("#141e27"))
#set par(justify: true,leading: .68em, spacing: .89em)
#set page(paper:"a4",
  margin: (left:20mm,right:20mm,top:21mm,bottom:19mm),
  header: context {
    set text(font:sans,size:8.5pt, fill:accent)
    [离散几何 #h(.5em) / #h(.5em) 平面单位距离 #h(1fr) 研究稿 #h(.5em) · #h(.5em) 2026.12]
    v(3pt)
    line(length:100%, stroke: .4pt + rgb("#a7c6c4"))
  },
  footer: context {
    set text(font:sans,size:8.4pt,fill:ink)
    [#h(1fr) #counter(page).display("1") #h(.3em) / #h(.3em) #counter(page).final().at(0)]
  })
#show heading: set text(font:sans,fill:ink)
#show heading.where(level:1): set text(size:21pt,weight: "bold")
#show heading.where(level:2): set text(size:14pt,fill:accent,weight: "bold")
#show heading.where(level:3): set text(size:11.4pt,weight: "bold")
#show heading.where(level:2): set block(above:1.65em,below:.85em)
#show heading.where(level:3): set block(above:1.1em,below:.75em)
#show strong: set text(fill:ink)
#show raw.where(block:true): it=>block(width:100%,inset:8pt,radius:3pt,fill:rgb("#f2f6f6"),it)
#show raw: set text(font:"DejaVu Sans Mono",size:8.5pt)
#show math.equation: set text(font: ("New Computer Modern Math","Noto Serif CJK SC"))
#let eqn(body,tag,i)=block(width:100%,breakable:false,above: .79em,below:.79em)[
  #layout(size=>{
    let w=measure(body).width
    let bound= size.width - if tag!="" {54pt} else {2pt}
    let sc=calc.min(1.0,bound/w)
    metadata((i,sc))
    if tag!="" {place(right+horizon, text(font:"Libertinus Serif",size:9.4pt,fill:ink)[(#tag)])}
    align(center, if sc < 1.0 {scale(x:sc*100%,y:sc*100%,reflow:true,body)} else {body})
  })
]

#let barlabel(label, body) = block(width:100%, breakable:false, above:14pt, below:10pt)[
  #text(font:sans,weight:"bold", size:11pt,fill:accent)[#label]
  #v(1pt)
  #body
]
#let pretitle = [平面单位距离的显式上界]
#v(5pt)
#text(font:sans,size:10pt,tracking:1.5pt,fill:accent)[ERDŐS 平面单位距离问题]
#v(8pt)
#text(font:sans,size:26pt,weight:"bold",fill:ink)[#pretitle]
#v(3pt)
#text(font:sans,size:11.5pt,fill:ink)[纸面候选证明与较弱上界的 Lean 4 核验]
#v(6pt)
#text(font:sans,size:9pt,fill:accent)[研究归档版 #h(.7em) / #h(.7em) 2026 年 12 月 30 日]
#v(12pt)
#block(fill:rgb("#ecf5f3"),inset:13pt,radius:3pt,width:100%)[
  #set par(leading:.75em)
  #strong[本稿未解决原问题。] 对平面上任意 $n$ 个互异点组成的集合 $P$，记
  $ U(P) = \| \{ \{ x,y \} subset.eq P : norm(x-y)_2 = 1 \} \|. $
  本次研究未能证明存在绝对常数 $C>0$ 使 $U(P) lt.eq C n^(5 \/ 4)$，也没有构造出反例。下列两个上界针对无序点对，都允许点集退化。
]
#barlabel([已形式化 · Lean 工程 v2],[
  将实平面等距识别为复平面。对某个与 $P$ 无关的常数 $A>0$，工程给出
  $ U(P) lt.eq A n^(4 \/ 3 - 1 \/ (2.7 dot.op 10^138)). $
  这是对 József Solymosi 的 Lean 工程所作的定量修改。核验入口为 #raw("QuantCheck.lean") 中的 #raw("unit_distances")。本次在已编译的依赖环境中检查了两个入口，并重放了项目模块。
])
#barlabel([纸面候选 · 正文第 1 至 13 节],[
  令 $K_0=10^20000000$，$L=2 dot.op 10^33$。正文提出更强的候选界
  $ U(P) lt.eq (2K_0)^(3 L) n^(4 \/ 3 - 10^(-36)). $
  证明先估计富单位圆的关联总数，再经实多项式分割计数。精确算术脚本检查了部分常数和多项式证书。整条论证仍需独立审查，未获 Lean 全文验证或同行评议。
])
#barlabel([未验证 · 仅供后续研究],[
  四指数行列式草稿要求对未截断的势差同时控制上、下界。正文第 10 节没有提供该条件。本文仅采用三指数版本。草稿单独保存在研究档案中。
])
#v(16pt)
#text(font:sans,weight:"bold", size:11pt,fill:ink)[正文导读]
#v(5pt)
#block(fill:rgb("#f2f6f7"),inset:12pt,radius:3pt,width:100%)[
  #set text(font:sans, size:9pt)
  #let guide(i,t,p) = [#text(fill:accent,weight:"bold")[#i] #h(6pt) #t #h(1fr) #text(fill:accent)[#p]]
  #grid(columns:(1fr,1fr),column-gutter:22pt,row-gutter:9pt,
    guide([§ 1–3],[选图、数域与网格],[02]),
    guide([§ 9–10],[尾部质量与势差],[15]),
    guide([§ 4–6],[路径得分与分组],[05]),
    guide([§ 11–12],[选列与行列式估计],[17]),
    guide([§ 7],[球面检验和多项式证书],[09]),
    guide([§ 13],[多项式分割与计数],[21]),
    guide([§ 8],[有序三元组估计],[13]),
    guide([附记],[核验范围与剩余障碍],[22]))
]
#v(1fr)
#line(length:100%,stroke:.4pt + rgb("#a7c6c4"))
#text(font:sans,size:9pt,fill:ink)[建议先读第 1、13 节了解逻辑关系。文末附公理、算术检查及尚存障碍的说明。]
#pagebreak()



= 平面单位距离的一个显式上界（加强稿）
<平面单位距离的一个显式上界加强稿>
#strong[研究稿 · 2026 年 12 月 30 日]

== 1. 命题、范围和方法
本稿证明下列较弱结论。所有有限小数都表示精确有理数，$log$ 取自然对数。

#strong[定理 1.] 设 $n gt.eq 1$，$P_0$ 是欧氏平面中 $n$ 个互异点的集合，$U \( P_0 \)$ 为其中无序单位距离对数。设

#eqn([$ K_0 = 10^20000000 \, #h(2em) L = 2 dot.op 10^33 \, #h(2em) B = 3.02 \, #h(2em) c = 10^(- 36) . $], "",1)

则

#eqn([$ U \( P_0 \) lt.eq \( 2 K_0 \)^(3 L) n^(4 \/ 3 - c) . $], "",2)

这与题问的 $5 \/ 4$ 仍有差距。$4 \/ 3 - 5 \/ 4 = 1 \/ 12$，本稿的节省小于 $1 \/ 12$。这里不会得到题问的反例。

核心结论直接估计关联数。称一条单位圆为 $k$-富圆，若指定点集中至少有 $k$ 个点在圆上。

#strong[定理 2.] 对任意整数 $k gt.eq K_0$ 及 $N gt.eq k^L$，给定 $N$ 个互异平面点和任意有限个互异的 $k$-富单位圆，它们的关联总数 $H$ 满足

#eqn([$ H < N^2 \/ k^(B - 1) . $], "",3)

圆心不必是给定的点，也允许圆心与点重合。因为 $k gt.eq 2$，由两点至多确定两个单位圆可知，全部 $k$-富圆本身也构成有限集。

#strong[来源与证明路线。] 本稿采用 OpenAI 的数域方法 \[O\] 以及 Solymosi \[S\] 的框架。特别是最大化选图、数域特化、两种路径分布、分位窗截断、标记覆盖、分层估计和多项式分割均沿用或改写自 \[S\]。下文独立给出所需论证。主要改动包括用三个独立的凸投影和无偏编码控制分组误差，用四次球面检验给出无穷处偏差，通过径向分布和有序三元组恢复比特变化，用两轮选列允许行点落在低次曲线上，以及用一族带符号单项式的行空间同时估计多个端点之间的势差。与 \[S\] 比较的基准是其 2026 年 12 月 29 日的 v1，推论 1.3 的指数节省为 $1 \/ \( 3.375 dot.op 10^149 \)$。本文没有证明文献优先权，也未经过同行评议。

除有限维线性代数、基础代数、初等实分析与概率外，使用下列已有定理。数域整数环的非零分式理想有唯一素理想分解，理想范数可乘。我们用它们说明乘积公式。平面分割用 Borsuk--Ulam 定理，即任意连续奇映射 $S^r arrow.r bb(R)^r$ 有零点。无穷处计算用格林公式。代数曲线交点数在本文内证明。没有用到猜想或对点集的一般位置限制。

== 2. 从关联数到带权二部图
反设定理 2 失败。设圆数为 $m$，平均度 $h_0 = H \/ m gt.eq k$。$H gt.eq N^2 \/ k^2.02 > 0$，故 $m > 0$ 且

#eqn([$ m h_0^2 = H h_0 gt.eq N^2 \/ k^1.02 . $], "",4)

保留原始二部关联图的全部边。置 $gamma = 0.33$，在点子集 $P$ 及圆心子集 $Q$ 上最大化

#eqn([$ frac(e \( P \, Q \) - \| Q \|, s_0^(1 + gamma)) \, #h(2em) s_0 = \| P \| \/ N + \| Q \| \/ m > 0 . $], "",5)

其中 $e \( P \, Q \)$ 为这两个集合之间的关联数。此后 $P \, Q$ 总指一组最大化的集合，$E$ 为其边集，$L_0 = \| E \| - \| Q \|$。和全图比较，$L_0 > 0$，两侧均非空，且

#eqn([$ H s_0^(1 + gamma) \/ 8 lt.eq L_0 lt.eq sqrt(\| Q \| sum_(q in Q) d \( q \) \( d \( q \) - 1 \)) lt.eq N sqrt(2 m) thin s_0^(3 \/ 2) . $], "",6)

第一步用 $H - m gt.eq H \/ 2$。第二步对 $\( d \( q \) - 1 \)_(+)$ 用柯西不等式。末步因有序异点对最多同属两个单位圆，此事实包括相切时只剩一个圆的情形，也可以由两点的垂直平分线与一个单位圆至多交于两点看出。于是

#eqn([$ s_0^0.17 gt.eq k^(- 0.51) \/ 16 \, quad s_0 gt.eq 2^(- 24) k^(- 3) \, quad s_0^gamma gt.eq 2^(- 8) k^(- 0.99) . $], "",7)

单独删除一个顶点，用 $\( 1 - x \)^(1 + gamma) lt.eq 1 - x$ 比较比值。删除点损失其度，删除圆心损失其度减一，因而圆心和点的度分别至少为 $1 + d_Q \, d_P$，其中

#eqn([$ d_Q = frac(L_0, m s_0) gt.eq k^0.01 / 2^11 gt.eq 10^190000 \, #h(2em) d_P = frac(L_0, N s_0) gt.eq N \/ k^4 . $], "",8)

对 $d_P$ 直接用 $H s_0^gamma \/ \( 8 N \) gt.eq N \/ \( 2^11 k^3.01 \)$。同理 $\| E \| gt.eq L_0 gt.eq N^2 \/ \( 2^35 k^6.01 \) gt.eq N^2 \/ k^7$。每个点的度至多 $2 N$，因为其每个关联圆至少还有一个邻点，且每个这样的邻点至多用在两个圆上。

设 $omega$ 是均匀边分布，$mu \, kappa$ 是点和圆心的边缘分布。给定任一端，另一端在邻居中均匀。每个点的质量至多 $k^8 \/ N$。记

#eqn([$ eta = 1 \/ d_Q \, #h(2em) rho = \| Q \| \/ \| E \| lt.eq eta lt.eq 10^(- 990) . $], "",9)

=== 2.1 小集与占优势的标签
另给每个点、圆心分别赋权 $1 \/ \( N s_0 \) \, 1 \/ \( m s_0 \)$，合计为一。称这套权重为选择权重。若 $U subset P \, V subset Q$ 的总选择权重为 $s$，令 $D = mu \( U \) + kappa \( V \)$，$b = omega \( U \, V \)$。对所选集合和补集分别用最大化性质得

#eqn([$ b lt.eq \( 1 - rho \) s^(1 + gamma) + \| V \| \/ \| E \| \, #h(2em) \( 1 - rho \) s lt.eq D - b . $], "1",10)

空集情形也成立。第二式用了 $1 - D + b lt.eq \( 1 - rho \) \( 1 - s \) + rho$。因为 $\| V \| \/ \| E \| lt.eq eta kappa \( V \)$，由此以及将两边的内部边质量相加可得

#eqn([$ b lt.eq 1.01 D^(1 + gamma) + eta D \, #h(2em) D - 2 b gt.eq \( 1 - rho \) g \( s \) \, quad g \( s \) = 1 - s^(1 + gamma) - \( 1 - s \)^(1 + gamma) . $], "2",11)

现在每个顶点带一个标签。若一条随机边两端标签不同的概率为 $beta$，令 $a$ 为单一标签的最大选择权重。对各标签求和 (1) 的第一式得 $1 - beta lt.eq \( 1 - rho \) a^gamma + rho$。由凹性，$1 - a lt.eq beta \/ \( \( 1 - rho \) gamma \)$。选此标签时，设两侧错过它的边缘质量之和为 $ell$。只有一端错过必为标签不同，故 $ell lt.eq beta + 2 \( 1 - a \) + 2 eta ell$，其中 (1) 用在两端都错过的矩形上。代入常数得 $ell lt.eq 8 beta$。以后取使 $ell$ 最小的标签，称为主标签，固定并列时的选择。仍有

#eqn([$ ell lt.eq 8 beta . $], "3",12)

还有两个方便的估计。令 $overline(e) = bb(E)_mu e \( p \)$ 是点侧标签的标准基向量 $e \( p \)$ 的均值。则

#eqn([$ min \( 1 \, ell \) lt.eq 5 beta \, #h(2em) bb(E)_mu parallel e \( p \) - overline(e) parallel^2 lt.eq 6 beta . $], "3a",13)

当 $beta gt.eq 0.2$ 时，用方差至多一即可。否则上文中 $a^gamma gt.eq 1 - beta \/ \( 1 - rho \) > 0.799$，而 $2^(- gamma) < 0.796$，故 $a > 1 \/ 2$。对该标签的补集，令 $s = 1 - a$。由 $g$ 的凹性，$g \( s \) gt.eq 2 g \( 1 \/ 2 \) s > 0.408 s$ 对 $0 < s lt.eq 1 \/ 2$ 成立。由 (1)--(2)，若两侧错过它的总概率为 $d$，则

#eqn([$ beta gt.eq \( 1 - rho \) dot.op 0.408 s \, #h(2em) d lt.eq beta + 2 dot.op 0.796 s + 2 eta d . $], "",14)

故 $d lt.eq 5 beta$，而单独点侧错过的概率至多 $beta + 0.796 s + eta d lt.eq 3 beta$。这也包括 $s = 0$。用该标签的标准基向量代替均值只会增大均方距离，且两个不同标准基向量的平方距离为二，故 (3a) 成立。

=== 2.2 两种路径分布
第一种分布从均匀边 $p q$ 出发，在圆心 $q$ 处再均匀抽点 $r$。第二种分布先将圆心分至至多 $J$ 类，从同分布的 $p q$ 出发，在点 $p$ 处从与 $q$ 同类的邻居中均匀抽 $q'$。分组稍后确定。第二种中，称固定的点及圆心类别组成的二元组为 $G$。若分组是随机的，先抽取整套分组，再独立取均匀边。关于 $G$ 的条件期望总是在已知整套分组的条件下计算。两种路径都允许抽回原顶点。分别给定 $q$ 或 $G$ 时，两端是独立同分布的抽取，每条路径的两条边都有分布 $omega$。以下记两种期望为 $bb(E)_1 \, bb(E)_2$。

第一种路径，给定 $p$ 时，抽回 $p$ 的条件概率不超过 $eta$，抽到任一指定 $r eq.not p$ 的条件概率至多 $2 \/ \( d_P d_Q \) lt.eq k^4 \/ N$。两上界分别来自圆心度下界和两点的公共邻居数。给定中间顶点时，第一种路径重复的概率也至多 $eta$。第二种路径给定中间点 $p$ 时，重复的概率是该点邻居所占类别数除以 $d \( p \)$，至多 $J \/ d_P$。最后一条是在给定 $p$ 后对类别平均的估计，未对每个类别作任何规模假设。

后文编码时还要用一个只依赖相对规模的估计。给定首点，第一种路径的任一指定异末点的条件概率至多为 $k^1.021 \/ \| P \|$。事实上

#eqn([$ frac(2 \| P \|, d_P d_Q) lt.eq frac(128 N^2 m s_0^(1 - 2 gamma), H^2) lt.eq 256 k^1.02 lt.eq k^1.021 . $], "3b",15)

这里用了 $\| P \| lt.eq N s_0$ 和 $H^2 \/ m = H h_0$。

== 3. 数域和两个网格
=== 3.1 保留所需等式与不等式
在原平面中把顶点写成复数 $y$。取由 $upright(i)$、所有 $y \, macron(y)$，以及点侧和圆心侧各自两份坐标表中一切非零差的逆元生成的 $bb(Q)$-子代数。它是非零有限生成代数。模掉一个极大理想得到数域 $K$。理由是有限生成的域代数必为有限扩张。确切地说，从有限生成元中取极大代数无关集 $T_1$，把其余生成元在 $bb(Q) \( T_1 \)$ 上的首一方程的系数分母都逆掉，则所得域整于 $bb(Q) \[ T_1 \, 1 \/ g_1 \]$，其中 $g_1$ 为分母乘积。域整于子环时子环是域，因为非零元的逆满足首一方程。若 $t in T_1$，选不使 $t - a$ 整除 $g_1$ 的有理数 $a$，则 $t - a$ 在该子环中不可逆。故 $T_1$ 为空，有限个代数生成元给出有限扩张。

记两坐标的像为 $z_y \, w_y$。每个坐标在同一侧上均为单射。对原图每条边 $e = p q$，

#eqn([$ d_e = z_p - z_q eq.not 0 \, #h(2em) w_p - w_q = d_e^(- 1) . $], "4",16)

只取原图边。即使特化后出现新的等式，所有度和路径概率仍按原图定义。不要求特化后两坐标互为共轭。

在此说明所用乘积公式。写 $n_K = \[ K : bb(Q) \]$。$K$ 含 $upright(i)$，在每对共轭嵌入中取一个，以通常模为绝对值，权 $alpha_v = 2 \/ n_K$。这些无穷处的权重之和为一。对素理想 $frak(p)$，用 $\| x \|_v = \( "N" frak(p) \)^(- "ord"_(frak(p)) \( x \))$，权 $alpha_v = 1 \/ n_K$，这是有限处的非阿基米德绝对值。对 $x eq.not 0$，主分式理想 $\( x \)$ 的范数为域范数的绝对值。对非零代数整数，此等式来自乘 $x$ 在整数环整基上的行列式绝对值等于像的指数，且行列式等于全部嵌入值的积。一般情形可清除分母。把分式理想范数按素理想分解展开即可得

#eqn([$ sum_v alpha_v log \| x \|_v = 0 \, #h(2em) h \( x \) := sum_v alpha_v log^(+) \| x \|_v = 1 / 2 sum_v alpha_v \| log \| x \|_v \| . $], "5",17)

此处 $log^(+) t = max \( 0 \, log t \)$，并约定 $\| 0 \|_v = 0$。高度对所有地方求和。网格与边的计算只用有限列表，保留全部无穷处和使某一 $d_e$ 或某一非零 $d_e - d_(e')$ 的模不为一的有限处即可。对本稿中两边组成路径时的差，这个列表充分，因为两个跳跃同时取负不影响其模，第二坐标差由 (4) 决定。

=== 3.2 阶、少数比例、分位窗
在每个保留的地方令

#eqn([$ a_(e \, v) = - log \| d_e \|_v \, quad Y_e \( s \) = upright(bold(1))_(s < a_(e \, v)) \, quad m_v = min { a : Pr_omega \( a_(e \, v) lt.eq a \) gt.eq 1 \/ 2 } \, quad zeta = upright(bold(1))_(s < m_v) . $], "",18)

写 $f = Pr_omega \( Y eq.not zeta \)$，即两种比特中较少的一种的概率。以下在地方已固定时省略 $v$。记 $integral_(A \, v)$ 为对该地方的指定实数区间或集合 $A$ 积分 $d s$ 并对相应网格取平均，$integral_A = sum_v alpha_v integral_(A \, v)$。未指定区域表示全实轴。网格平均只对有关变量实施，独立于选边。于是

#eqn([$ S = integral f = sum_v alpha_v bb(E)_omega \| a_(e \, v) - m_v \| \, #h(2em) 2 h \( d_e \/ d_(e') \) = integral \| Y_e - Y_(e') \| . $], "6",19)

尤其 $S$ 有限。固定

#eqn([$ sigma = 10^(- 42) \, #h(2em) R_0 = 240 max \( 1 \, S \/ 230 \) \, #h(2em) \( tau \, T_0 \) = cases(delim: "{", \( 1 \/ 80 \, 84 \) & S lt.eq 230 \,, \( 1 \/ 8000 \, 8000 \) & S > 230 .) $], "",20)

以下称两种选择分别为甲、乙。$S$ 在分组、取网格和选择窗口之前已经确定。

对 $theta = tau \, sigma$，令左分位点为使 $Pr \( a lt.eq x \) gt.eq theta$ 的最小 $x$，右分位点为使 $Pr \( a gt.eq x \) gt.eq theta$ 的最大 $x$。闭区间内含中位数，除零测集外 $f gt.eq theta$，区间外 $f lt.eq theta$。其外的边阶总概率不超过 $2 theta$。称落在未加宽的 $tau$ 区间的边阶为典型。把两个区间在无穷处向两端各加宽 $100 + t$，其中 $0 lt.eq t lt.eq 600$，在第 4 节按每个无穷处选择，同一地方两窗取相同的 $t$，有限处不变。所得小窗为 $cal(C)$，大窗减小窗为 $cal(B)$，大窗外为 $cal(F)$，另记 $cal(R) = cal(B) union cal(F)$。定义 $S_A = integral_A f$。有

#eqn([$ T = integral_(cal(C)) 1 lt.eq S \/ tau + 1400 lt.eq T_0 R_0 \, #h(2em) integral_(cal(C) union cal(B)) 1 lt.eq S \/ sigma + 1400 lt.eq R_0 \/ sigma . $], "7",21)

分位点有原子、两个分位点相同或某个有限处窗口长度为零都允许。

=== 3.3 实际相等和理想相等
在有限处，第一坐标按 $\| Delta z \|_v lt.eq e^(- s)$ 分等价类，第二坐标按 $\| Delta w \|_v lt.eq e^s$ 分等价类。由超度量三角不等式确为等价关系。在无穷处，分别放独立的半开正方形网格，边长为 $g_0 e^(- s) \, g_0 e^s$，常数 $g_0$ 马上给出。网格各自均匀旋转并在基本方块内均匀平移。每一网格用于全体顶点。把等价类或方块编号称为标签。给定一对顶点，第一、二坐标标签的相等指示量记为 $r_z \, r_w$，记 $Phi = r_z + r_w - 1$。

边 $e$ 上理想的相等指标是 $\( Y_e \, 1 - Y_e \)$。$xi_e$ 表示实际二元组与之不同，$lambda_e^(upright(l o s s))$ 表示理应相等的那个标签不相等，$iota = bb(E)_omega xi_e$。这些量在有限处几乎处处为零。下文的几乎处处结论可同时排除有限多个阶的等号。

先以常数 $4$ 作网长系数，给定非零第一坐标距离 $e^(- u)$，同格概率为 $Pr \( s < u + X_4 \)$。给定非零第二坐标距离 $e^d$，同格概率为 $Pr \( s > d - X_4 \)$。若 $A gt.eq B' gt.eq 0$ 是两个绝对方向余弦排好序后的值，则平移平均给出

#eqn([$ Pr \( X_4 > x divides A \, B' \) = \( 1 - A e^x \/ 4 \)_(+) \( 1 - B' e^x \/ 4 \)_(+) . $], "",22)

确实，每个坐标轴上同格的概率是投影距离占网长的比例从一中扣掉后取正部。旋转使方向分布一致。积分生存函数减去 $upright(bold(1))_(x < 0)$，令 $r = B' \/ A$，得

#eqn([$ bb(E) \[ X_4 divides A \, B' \] = log 4 - 1 + 1 / 2 log \( 1 + r^2 \) - r \/ 2 . $], "",23)

导数是 $- \( 1 - r \)^2 \/ \( 2 \( 1 + r^2 \) \)$，两端值在 $\[ 0 \, 0.39 \)$。取 $g_0 = 4 exp \( - bb(E) X_4 \)$，则 $8 \/ 3 < g_0 lt.eq 4$。上述同格概率中的 $X_4$ 相应换成 $X = X_4 - bb(E) X_4$，生存函数中的 $4$ 换成 $g_0$。有 $bb(E) X = 0$，$X lt.eq log \( 4 sqrt(2) \) < 1.75$，且对 $x gt.eq 0$ 有 $Pr \( X < - x \) lt.eq \( sqrt(2) \/ g_0 \) e^(- x) < 0.54 e^(- x)$。用 $bb(E) \( A + B' \) = 4 \/ pi$ 和 $bb(E) \( A B' \) = 1 \/ pi$ 积分负尾，得

#eqn([$ bb(E) X^(-) = frac(4 \/ g_0 - 1 \/ \( 2 g_0^2 \), pi) < 0.46 \, #h(2em) bb(E) \| X \| < 0.92 \, #h(2em) bb(E) X^2 lt.eq 2 dot.op 0.54 + 1.75 dot.op 0.46 < 1.9 . $], "",24)

这里 $t^(-) = max \( 0 \, - t \)$，最后一式用了正负部一阶矩相等。由此对每条边

#eqn([$ integral xi_e lt.eq 1.84 \, quad integral Phi \( e \)^(-) lt.eq integral lambda_e^(upright(l o s s)) lt.eq .92 \, quad integral Phi \( e \) = 0 . $], "8",25)

第一式按两个标签的误差长度相加。第二式只计应相等而未相等的长度。末式计入两个有符号的误差。特别地，对每一条边，$integral_(cal(C)) Phi \( e \) lt.eq F_e$，其中

#eqn([$ F_e = integral_(cal(R)) xi_e \, #h(2em) I_(cal(R)) = integral_(cal(R)) iota lt.eq 4 tau \, quad I_(cal(F)) = integral_(cal(F)) iota lt.eq 4 sigma . $], "9",26)

事实上在相应的未加宽区间内的边阶，窗口外的每个误差积分至多 $bb(E) \( - 100 - X \)_(+) lt.eq 0.54 e^(- 100)$，其余的边占比至多 $2 theta$，用 (8)。对两个 $theta$ 都有 $3.68 theta + 1.08 e^(- 100) < 4 theta$。

=== 3.4 主标签和同时漏标
在 $zeta = 1$ 时称第一坐标为多数坐标，在 $zeta = 0$ 时称第二坐标为多数坐标。另一个称少数坐标。多数坐标的主标签按 (3) 选择，$I_y$ 为顶点 $y$ 错过这个标签的指示量。多数坐标上随机边的不同标签概率至多 $f + iota$。置 $ell = bb(E)_omega \( I_p + I_q \)$，$j = bb(E)_omega I_p I_q$，$c_A = integral_A j$。于是

#eqn([$ ell lt.eq 8 \( f + iota \) \, #h(2em) ell - 2 j lt.eq f + iota . $], "10",27)

下列改进用在尾部。若 $f lt.eq theta$，$theta = 1 \/ 8000$ 或 $sigma$，则

#eqn([$ j lt.eq 0.75 thin theta^gamma f + 20 iota . $], "11",28)

若 $iota > 0.25 f$，由 $j lt.eq ell \/ 2$ 得证。否则错过标签的两个顶点集的总选择权重 $s$ 由 (1) 至多为 $ell \/ \( 1 - rho \) lt.eq 10.01 theta$。用 (2) 以及 $1 - \( 1 - s \)^(1 + gamma) gt.eq \( 1 + gamma \) s \( 1 - s \)^gamma$、$\( 1 - s \)^gamma gt.eq 1 - s$，

#eqn([$ f + iota gt.eq \( 1 - rho \) g \( s \) gt.eq \( 1 - rho \) s #scale(x: 120%, y: 120%)[\(] 1.33 \( 1 - s \) - s^gamma #scale(x: 120%, y: 120%)[\)] . $], "",29)

先用 $s lt.eq 10.01 \/ 8000$，此时 $s^gamma < 0.111$，右端至少为 $1.21 s$。故 $s lt.eq 1.034 theta$。再代入得到 $s^gamma < 0.053$，右端至少为 $1.275 s$。因此 $s lt.eq .786 \( f + iota \)$。由 (1)，

#eqn([$ j lt.eq \( 0.786 f \)^(1 + gamma) + 2 iota + 10 eta f lt.eq 0.75 theta^gamma f + 20 iota . $], "",30)

这里 $x^(1 + gamma)$ 在单位区间导数不超过二，$0.786^1.33 < 0.74$。包括 $f = 0$ 的情形。积分得到

#eqn([$ c_(cal(R)) lt.eq 0.039 S_(cal(R)) + 80 tau quad \( upright("乙") \) \, #h(2em) c_(cal(F)) lt.eq 10^(- 13) R_0 quad \( upright("甲、乙") \) . $], "12",31)

这里先固定网格再估算，未对凸幂用反向 Jensen 不等式。(10) 和 (8) 也说明每个顶点的漏标积分都有限，因为每个边缘原子质量为正。各处标签只需记录有限顶点集的相等关系，所有规则均可取为可测的。即使 $cal(F)$ 无限长，只要多数标签有不同，就存在漏标顶点，因此该部分的多数标签差异可积。

== 4. 路径得分和截断损失
考虑一条路径 $y$---$x$---$y'$。两条边记为 $e \, e'$，两端为异点时令从中间向两端的第一坐标差为 $delta_1 \, delta_2$，第二坐标差相应为 $delta_1^(- 1) \, delta_2^(- 1)$。令

#eqn([$ a = - log \| delta_1 \|_v \, quad b = - log \| delta_2 \|_v \, quad u = - log \| delta_1 - delta_2 \|_v \, quad d = log \| delta_1^(- 1) - delta_2^(- 1) \|_v . $], "",32)

有 $u + d = a + b$。把当前地方的中央窗写为 $\[ l \, r \]$，记 $x^(*) = max \( l \, min \( x \, r \) \)$。定义路径损失

#eqn([$ frak(D) = sum_v alpha_v \| u^(*) + d^(*) - a^(*) - b^(*) \| . $], "",33)

重复端点时定义 $u^(*) = r \, d^(*) = l$，此时 $frak(D) lt.eq T$。置 $Delta_i = bb(E)_i frak(D)$。在多数坐标上记不同标签的指标为 $b_(x y)$，并写

#eqn([$ D_(+) = 1 / 2 \( b_(x y) + b_(x y') \) - b_(y y') \, #h(2em) cal(P) = cases(delim: "{", Phi \( y \, y' \) - \( Phi \( e \) + Phi \( e' \) \) \/ 2 \, & cal(C) \,, 2 D_(+) \, & cal(R) .) $], "",34)

#strong[路径不等式。] 存在非负的边代价 $K \( e \)$，$bb(E)_omega K \( e \) lt.eq 8.25 tau \/ 600$，使两端互异时

#eqn([$ integral cal(P) + frak(D) lt.eq K \( e \) + K \( e' \) . $], "13",35)

为证明这一点，先对两坐标差均非零的一对顶点计算中央两坐标不同标签数，加尾部多数坐标不同标签数的两倍。用 $i = u + X \, j = d - X$ 表示两坐标的位移，有限处置 $X = 0$。因只取两个边缘期望之和，可用同一个随机变量表达。多数坐标在左尾为第一坐标，在右尾为第二坐标。记 $Psi \( t \) = "dist" \( t \, \[ l \, r \] \)$，所求积分在取位移期望之前为

#eqn([$ r - l - i^(*) + j^(*) + 2 \( l - i \)_(+) + 2 \( j - r \)_(+) = r - l - i + j + Psi \( i \) + Psi \( j \) . $], "",36)

由 (5) 对地方加权再平均后，前四项共为 $T$。这里所用的两端异点在同一侧，两坐标差均非零。对于每一条入射边也一样，其中第一、二坐标的阶都用该边的阶。于是相减后

#eqn([$ integral cal(P) = sum_v alpha_v (1 / 2 B_v \( a \, a \) + 1 / 2 B_v \( b \, b \) - B_v \( u \, d \)) \, #h(2em) B_v \( i \, j \) = bb(E) \[ Psi \( i + X \) + Psi \( j - X \) \] . $], "",37)

先去掉位移。令 $p_1$ 为 $\( t - r \)_(+)$ 在 $u \, d$ 上的和减去在 $a \, b$ 上的和，$p_2$ 对 $\( l - t \)_(+)$ 同样定义。由未截断的和相同，加上截断损失后的地方贡献为 $- p_1 - p_2 + \| p_1 - p_2 \| = - 2 min \( p_1 \, p_2 \)$。一对数之和固定时，这两个正部和都是较大者的非减 $1$-Lipschitz 函数，这由分段线性斜率可知。在有限处，$a eq.not b$ 时 $u = min \( a \, b \)$，所以两组的最大值相同。$a = b$ 时外侧的最大值至少是中点。因此两个 $p_i$ 均非负。

下面的估计改为在无穷处选择窗口宽度。设 $a_1 = min \( a \, b \)$，$a_2 = max \( a \, b \)$，$g = a_2 - a_1$，$z = \( a_2 - max \( u \, d \) \)_(+)$。则

#eqn([$ z lt.eq 1.5 e^(- g) . $], "",38)

若 $g lt.eq log 2$，由中点界 $z lt.eq g \/ 2$ 即可。否则用较长跳跃的长度减去较短跳跃的长度，得 $u lt.eq a_1 - log \( 1 - e^(- g) \)$。用和相同及 $- log \( 1 - h \) lt.eq 2 \( log 2 \) h$（$0 lt.eq h lt.eq 1 \/ 2$，凸性）即得上界。

$p_1 \, p_2$ 均不小于 $- z$。若 $p_1 < 0$，必须有 $a_1 < r < a_2$，因为对固定和的一对数，右正部和在门槛落于原来两数以外时不可能再变小。若 $p_2 < 0$ 则相应有 $a_1 < l < a_2$。从而

#eqn([$ - 2 min \( p_1 \, p_2 \) lt.eq 3 e^(- \( a_2 - r \)) upright(bold(1))_(a_2 > r) + 3 e^(- \( l - a_1 \)) upright(bold(1))_(a_1 < l) . $], "",39)

恢复位移时，外侧项由凸性和 $bb(E) X = 0$ 不增加贡献。入射项在阶为 $a$ 的边上至多需付

#eqn([$ 1 / 2 bb(E) sum_(b' in { l \, r }) \( \| X \| - \| a - b' \| \)_(+) . $], "",40)

这由对两个正部逐一代入 $a + X \, a - X$ 并相加得到。令 $K_v \( a \)$ 为这一项加上 $3 e^(- \( a - r \)) upright(bold(1))_(a > r) + 3 e^(- \( l - a \)) upright(bold(1))_(a < l)$。上面所有额外代价至多为 $K_v \( a \) + K_v \( b \)$。

令加宽量中的 $t$ 在 $\[ 0 \, 600 \]$ 上均匀抽取。若 $a$ 典型，$K_v \( a \)$ 至多为 $0.54 e^(- 100)$。否则其对 $t$ 的平均至多为 $\( 3 + 1.9 \/ 2 \) \/ 600$。确实，两个指数项至多有一个可能非零，指数积分至多一。两端点各自跑过的区间不相交，两个三角形项的积分和至多是底长 $2 \| X \|$、高 $\| X \|$ 的三角形面积。典型以外的质量至多为 $2 tau$，故在每个无穷处都能先固定一个 $t$，使 $bb(E)_omega K_v \( a_(e \, v) \) lt.eq 8.25 tau \/ 600$。此选择只看原边分布，独立于所有分组。定义 $K \( e \)$ 为这些 $K_v \( a_(e \, v) \)$ 在无穷处的加权和，便证明了 (13)。

对任意两个顶点，直接按是否具有主标签分情况，得到

#eqn([$ 0 lt.eq I_y + I_x - b_(x y) lt.eq 2 I_x I_y . $], "",41)

于是

#eqn([$ 2 D_(+) gt.eq 2 I_x - I_y - I_(y') - 2 I_x I_y - 2 I_x I_(y') . $], "14",42)

这一下界在 $cal(F)$ 上可积。两种路径的右侧期望加起来，线性项相消，余项积分为 $- 8 c_(cal(F))$。

== 5. 把两种路径的期望相加
在每一网格内按坐标分别用标准基向量 $e_(+) \( y \) \, e_(-) \( y \)$ 表示多数、少数坐标标签。令 $e_0 = bb(E)_mu e_(+) \( p \)$ 为多数坐标在点侧的均值。用正交直和记下列向量，内积包含相应的区域积分和网格平均，

#eqn([$ A_y = (\( e_(+) \( y \) - e_0 \) \|_(cal(C)) \, sqrt(2) \( e_(+) \( y \) - e_0 \) \|_(cal(B))) \, #h(2em) B_y = e_(-) \( y \) \|_(cal(C)) \, #h(2em) W_y = \( A_y \, B_y \) . $], "",43)

这些向量可放在有限维欧氏空间。对每种相等关系和区域用一份坐标，乘以该关系在区域内出现的积分质量的平方根，忽略零质量模式即可。后文的附加标记也按相等关系选择。这样计算与逐网格积分完全相同。

令 $M_q = bb(E) \[ W_p divides q \]$，$N_G = bb(E) \[ W_q divides G \]$。用下标 $cal(C) \, cal(B)$ 表示将向量限制在相应的区域，#strong[保留] $cal(B)$ 上已有的 $sqrt(2)$ 系数。写

#eqn([$ cal(E)_U = bb(E) parallel \( M_q - N_G \)_U parallel^2 \, #h(2em) b_U = bb(E) chevron.l \( M_q \)_U \, \( N_G - W_q \)_U chevron.r quad \( U = cal(C) \, cal(B) \) . $], "",44)

$bb(E)$ 在此及以下表示均匀边平均，并在涉及分组时包括分组随机性。令 $cal(E) = cal(E)_(cal(C)) + cal(E)_(cal(B))$，$b_(*) = b_(cal(C)) + b_(cal(B))$。固定一组分组后再平均也给出下式，

#eqn([$ sum_(i = 1)^2 integral_U bb(E)_i cal(P) = cal(E)_U + 2 b_U . $], "15",45)

事实上每个所用坐标，其两端标签相等指标为未平移基向量的内积。减去同一向量带来的线性项在两种路径相加时平均相消，因为每条入射边都有分布 $omega$，两种分布交换中间顶点所在侧。两种外侧内积条件平均分别为 $parallel M_q parallel^2 \, parallel N_G parallel^2$，入射项合计减去 $2 chevron.l M_q \, W_q chevron.r$，展开平方即 (15)。尤其 (15) 与 $cal(B)$ 尾部的系数二吻合。

置

#eqn([$ L_s = sum_(i = 1)^2 integral_(cal(C)) bb(E)_i Phi \( y \, y' \) . $], "",46)

对满足 $J \/ d_P lt.eq 10^(- 100)$ 的任何分组方案，(13)--(15) 给出

#eqn([$ cal(E) + Delta_1 + Delta_2 lt.eq 33 tau \/ 600 + 8 c_(cal(F)) + 10^(- 50) R_0 - 2 b_(*) \, $], "16",47)

#eqn([$ L_s + cal(E)_(cal(B)) + Delta_1 + Delta_2 lt.eq 33 tau \/ 600 + 8 tau + 8 c_(cal(F)) + 10^(- 50) R_0 - 2 b_(cal(B)) . $], "17",48)

详言之，在 (13) 中先把 $cal(F)$ 上的项换成 (14) 的右侧，再恢复重复路径。重复时中央和边界部分的积分各以每层二为上界，$frak(D) lt.eq T$，(14) 的右侧至多 $2 I_x$，只牵涉中间顶点。故重复路径所需额外代价至多

#eqn([$ \( eta + J \/ d_P \) #scale(x: 120%, y: 120%)[\(] 3 R_0 \/ sigma + 16 \( S + I_(cal(R)) \) #scale(x: 120%, y: 120%)[\)] lt.eq 10^(- 50) R_0 \, $], "",49)

这里用第 2.2 节给定中间顶点的重复概率和 (10)。没有在去掉重复路径后重归一化。两种分布中 (13) 的右侧代价之和至多 $33 tau \/ 600$，再用 (14) 和 (15) 给出 (16)。保留中央外侧得分而恢复两份入射得分时，按 (8)--(9) 至多增加 $2 I_(cal(R))$，得到 (17)。

== 6. 圆心分组的构造
本节先控制边界分量及 $L_s$，再估计中央少数分量的邻居均值，最后控制总误差。这样的顺序避免用尚待证明的总误差界。

=== 6.1 覆盖和三个分量
在每个中央网格，选一个顶点标记 $chi_y in { 0 \, 1 }$，要求少数坐标标签相等的每条边至少有一端被标记。使 $bb(E)_omega \( chi_p + chi_q \)$ 最小，固定并列选择。则

#eqn([$ integral_(cal(C)) bb(E)_omega \( chi_p + chi_q \) lt.eq 5 \( S + 1.84 \) + 4 log 64 lt.eq 5 R_0 . $], "18",50)

在有限处，多数坐标漏标的顶点即为可用覆盖，因边不可能同时在两坐标上相等，除去有限个阈值即可。也可标记全部点侧顶点。由 (3a) 取两者较小即可。在无穷处，当 $\| s - m_v \| lt.eq log 64$ 时标记全部顶点。其余层保留少数坐标的网格，把多数坐标的层向中位数移 $log 64$，令新的多数网格中漏标者组成覆盖。此时多数网格的边长除以 $64$，若同一边在少数网格及新多数网格中均相等，两坐标距离之积至多 $2 dot.op 16 \/ 64 < 1$，与 (4) 矛盾。仍可改为标记全部点侧顶点。对新网格的两种选择取较小值，再按新网格平均。两侧移动后的层区间不相交，(3a)、(8) 及多数坐标不同概率至多 $f + iota$ 证明 (18)。最后用 $R_0 gt.eq S + 10$。

以 $chi_y B_y$ 表示在各网格按标记保留相应少数坐标。分别取

#eqn([$ V_(p \, 1) = A_p \, #h(2em) V_(p \, 2) = chi_p B_p \, #h(2em) V_(p \, 3) = \( 1 - chi_p \) B_p \, #h(2em) \( a_1 \, a_2 \, a_3 \) = \( 12 \, 5 \, T_0 \) . $], "",51)

由 (3a)、(7)--(8) 和 (18)，

#eqn([$ bb(E)_mu parallel V_(p \, i) parallel^2 lt.eq a_i R_0 \, #h(2em) v_(p \, i) = V_(p \, i) \/ sqrt(a_i R_0) \, #h(2em) parallel v_(p \, i) parallel lt.eq 10^22 . $], "19",52)

第一分量的均方界用了中央多数方差至多 $6 \( f + iota \)$，边界乘二，积分后至多 $12 \( S + 1.84 \)$。逐点上界用 (7)，因为任一标准基向量与概率向量的平方距离至多为二。另由条件 Jensen 不等式，

#eqn([$ bb(E)_omega parallel A_q - bb(E) \[ A_p divides q \] parallel^2 lt.eq bb(E)_omega parallel A_q - A_p parallel^2 lt.eq 4 \( S + 1.84 \) . $], "20",53)

=== 6.2 逐点近似
三个分量分别使用下表中的正整数 $t_i \, h_i$。两个参数分别控制近似精度与独立抽取的次数。

#figure(
  align(center)[#table(
    columns: 4,
    align: (auto,right,right,right,),
    table.header([选择], [$i$], [$t_i \/ 10^12$], [$h_i \/ 10^6$],),
    table.hline(),
    [甲], [1], [2.5], [33],
    [甲], [2], [7], [8],
    [甲], [3], [3.2], [66],
    [乙], [1], [1.3], [24],
    [乙], [2], [16], [1.25],
    [乙], [3], [1.65], [470],
  )]
  , kind: table
  )

暂时固定一个分量，省去下标 $i$，写 $a_0 = bb(E)_mu parallel v_p parallel^2 lt.eq 1$。令 $r_p = parallel v_p parallel$，$x_p = v_p \/ r_p$，当 $r_p = 0$ 时令 $x_p = 0$。从 $y_p = 0$ 开始近似 $x_p$。所有 $y_p$ 都限制在闭单位球内，若处理的是第二或第三分量，还要求其逐坐标非负。这个闭凸集包含所有目标 $x_p$。令 $u_p = x_p - y_p$，始终使 $parallel u_p parallel lt.eq 1$。

只要

#eqn([$ bb(E)_kappa parallel bb(E) \[ r_p u_p divides q \] parallel^2 > \( eta + 1.01 \/ t \) a_0 \, $], "21",54)

就能找到一个方向 $z$，$parallel z parallel lt.eq 1$，使所有满足 $chevron.l u_p \, z chevron.r > 1 \/ t$ 的点的 $mu \( p \) r_p^2$ 之和大于 $0.01 a_0 \/ \( k^1.021 t \)$。确实，(21) 左侧是 $bb(E)_1 r_p r_(p') chevron.l u_p \, u_(p') chevron.r$，其中 $p'$ 为第一种路径的末点。重复的贡献至多 $eta a_0$，内积至多 $1 \/ t$ 的非重复部分贡献至多 $a_0 \/ t$，这里用了 $2 r_p r_(p') lt.eq r_p^2 + r_(p')^2$ 和对称性。在其余非重复对上 $r_p r_(p')$ 的积分大于 $0.01 a_0 \/ t$，故在同一区域 $r_p^2$ 的积分也大于此数。给定 $p$，任一异点 $p'$ 的条件概率至多 $k^1.021 \/ \| P \|$，见 (3b)。对 $p'$ 求和再取平均，某个 $z = u_(p')$ 即可。

记录这个方向。对所有命中的点，把 $y_p + z \/ t$ 正交投影到上述闭凸集，作为新的 $y_p$。投影不会增加到目标的距离，这是由最近点的变分不等式可得，或沿最近点到目标的线段求单侧导数。投影前

#eqn([$ parallel u_p - z \/ t parallel^2 < parallel u_p parallel^2 - 1 \/ t^2 . $], "",55)

故每个点至多命中 $t^2$ 次，且 $bb(E)_mu r_p^2 parallel u_p parallel^2$ 每步下降超过 $0.01 a_0 \/ \( k^1.021 t^3 \)$。若 $a_0 = 0$，无须任何更新。否则至多 $100 k^1.021 t^3$ 步便终止。令

#eqn([$ m_q = bb(E) \[ v_p divides q \] \, #h(2em) m_q^0 = bb(E) \[ r_p y_p divides q \] . $], "",56)

终止时

#eqn([$ bb(E)_kappa parallel m_q - m_q^0 parallel^2 lt.eq \( eta + 1.01 \/ t \) a_0 lt.eq 1.02 \/ t . $], "22",57)

投影按统一规则执行，因此只需知道某个点按顺序命中的方向，就可以从零恢复其 $y_p$。把零方向加入，补齐长度至 $t^2$。每一位置有至多 $100 k^1.021 t^3 + 1 lt.eq k^1.03$ 种选择。得到的向量清单包含零，长度至多 $k^(1.03 t^2)$。

=== 6.3 无偏编码
给每个圆心 $q$ 定义 $g_q = ceil.l 1000 bb(E) \[ r_p divides q \] ceil.r \/ 1000$。若 $g_q > 0$，则 $m_q^0 \/ g_q$ 是上面清单中向量的凸组合，用权 $Pr \( p divides q \) r_p \/ g_q$ 再以零补足。按此组合独立抽取 $h$ 次，平均后乘 $g_q$，得随机向量 $hat(m)_q$。$g_q = 0$ 时取零。对各圆心、各分量独立作此抽取，得到整套编码。给定圆心时编码期望为 $m_q^0$，均方误差至多 $g_q^2 \/ h$。由 Jensen，

#eqn([$ bb(E)_kappa g_q^2 lt.eq \( 1 + 0.001 \)^2 < 1.02 \, #h(2em) bb(E) parallel m_q^0 - hat(m)_q parallel^2 lt.eq 1.02 \/ h . $], "23",58)

用三个分量的尺度及清单抽取序列共同分组。每个尺度至多 $k$ 种，因 $r_p lt.eq 10^22$。因此对每一次实现，

#eqn([$ J lt.eq k^(3 + 1.03 sum_i t_i^2 h_i) lt.eq k^(1.7 dot.op 10^33) \, #h(2em) J \/ d_P lt.eq k^(1.7 dot.op 10^33 + 4 - L) < 10^(- 100) . $], "",59)

故 (16)--(17) 适用。后文对编码也取期望，第一种路径分布始终不依赖于它。

=== 6.4 先控制有符号的外侧得分
把向量三个分量乘回相应的缩放因子 $sqrt(a_i R_0)$，并将后两个少数分量相加。这个线性映射将三份 $m_q \, m_q^0 \, hat(m)_q$ 分别送到 $M_q \, M_q^0 \, C_q$。置

#eqn([$ v_i = 1.02 a_i \( 2 \/ t_i + 1 \/ h_i \) \, #h(2em) w_i = 2 sqrt(1.02 a_i D'_i \/ t_i) \, #h(2em) \( D'_1 \, D'_2 \, D'_3 \) = \( 4 \, T_0 + 4 \, 9 \) . $], "",60)

由 (22)--(23)，

#eqn([$ bb(E) parallel M_q - C_q parallel^2 lt.eq R_0 sum_i v_i . $], "24",61)

两个少数分量的确定性残差之和的平方范数至多为两者平方范数之和的二倍。随机误差给定圆心后独立、均值为零，所以其交叉项期望为零。只限制至 $cal(B)$ 时 (24) 右端可换成 $R_0 v_1$。

$C_q$ 在给定分组的每个类别中为常量。用 $bb(E) \[ W_q divides G \] = N_G$，以及编码给定 $q$ 时的无偏性，得

#eqn([$ - b_(*) = bb(E) chevron.l M_q - M_q^0 \, W_q - M_q chevron.r + bb(E) chevron.l M_q - C_q \, M_q - N_G chevron.r . $], "25",62)

先在 $- b_(*) = bb(E) chevron.l M_q \, W_q - N_G chevron.r$ 的第一因子中减去 $C_q$，再把第二因子拆成 $W_q - M_q$ 及 $M_q - N_G$。只有前一项不含随机组均值，故只在这里用无偏性。此式同样适用于限制在 $cal(B)$ 上的向量和 $- b_(cal(B))$。

在该限制下，(20)、(22)、(24) 和 $2 u v lt.eq u^2 + v^2$ 给出

#eqn([$ - 2 b_(cal(B)) lt.eq \( w_1 + v_1 \) R_0 + cal(E)_(cal(B)) . $], "",63)

代入 (17)，消去 $cal(E)_(cal(B))$，用 (12) 得

#eqn([$ L_s lt.eq \( 33 \/ 600 + 8 \) tau + \( w_1 + v_1 + 10^(- 12) \) R_0 lt.eq cases(delim: "{", 0.11 R_0 \/ 240 & upright("甲") \,, 0.005 R_0 \/ 240 & upright("乙") .) $], "26",64)

以 $M_(q \, -)$ 记 $M_q$ 的少数分量。在中央每层，$Phi$ 等于少数标签相等指标减去多数标签不同指标。两种路径的多数标签不同概率各至多 $2 \( f + iota \)$，由两条入射边的并集界可知。第一种路径少数标签相等概率的积分等于 $bb(E)_kappa parallel M_(q \, -) parallel^2$，第二种的该项非负，故

#eqn([$ bb(E)_kappa parallel M_(q \, -) parallel^2 lt.eq L_s + 4 \( S + 1.84 \) lt.eq 4 R_0 . $], "27",65)

=== 6.5 总误差
再用 (25) 的完整形式。第一项中，来自 $A$ 的残差与 $A_q - bb(E) \[ A_p divides q \]$ 配对，标记点的少数残差与 $B_q - M_(q \, -)$ 配对。#strong[未标记点的少数残差]与 $\( 1 - chi_q \) B_q$ 的内积非正。真实未标记邻居均值的这一内积为零，因为覆盖不允许一条少数标签相等的边两端都未标记。减去的近似均值逐坐标非负，这是投影时保留非负性的理由。因此作上界时可把未标记点残差的配对向量改成 $chi_q B_q - M_(q \, -)$。

三个配对向量的均方依次至多为 $D'_i R_0$。第一项用 (20)，后两项用 (7)、(18)、(27)，且相减前两个向量非负，故范数平方至多为原来两个范数平方之和。由 (22) 和柯西不等式，

#eqn([$ 2 bb(E) chevron.l M_q - M_q^0 \, W_q - M_q chevron.r lt.eq R_0 sum_i w_i . $], "",66)

对 (25) 的第二项用 $2 u v lt.eq 6 u^2 + v^2 \/ 6$ 和 (24)。代入 (16)，得

#eqn([$ 5 / 6 cal(E) + Delta_1 + Delta_2 lt.eq 33 tau \/ 600 + (10^(- 12) + sum_i \( w_i + 6 v_i \)) R_0 . $], "",67)

为方便复算，按甲、乙的顺序，$10^6 w_i$ 的逐项上界可取 $\( 8.86 \, 16.02 \, 31.05 \)$、$\( 12.28 \, 101.03 \, 421.95 \)$，$10^6 v_i$ 的上界可取 $\( 0.371 \, 0.638 \, 1.299 \)$、$\( 0.511 \, 4.081 \, 17.372 \)$。故

#eqn([$ cal(E) + Delta_1 + Delta_2 lt.eq cases(delim: "{", 0.021 & upright("甲") \,, 0.193 S \/ 230 & upright("乙") .) $], "28",68)

== 7. 无穷处的强制偏差
记 $cal(E)_oo$ 为中央区两坐标均方偏差 $cal(E)_(cal(C))$ 中来自无穷处的部分。分组可以任意。本节用光滑检验与有限项的多项式证书证明

#eqn([$ 0.995 lt.eq sqrt(27.4 cal(E)_oo) + 13.6 tau + 2 dot.op 10^(- 30) . $], "A",69)

=== 7.1 网格偏差与光滑检验
在复平面上取边长为 $l$ 的正方形网格，旋转均匀，平移在一个基本方块内均匀。对于总质量为零的有限实符号测度 $mu$，记

#eqn([$ Q_J \( mu \) = integral_J bb(E)_(upright(g r i d)) sum_B mu \( B \)^2 thin frac(d l, l) $], "",70)

为网格偏差，$B$ 遍历半开方块。两点同格概率是 $k \( \| x - y \| \/ l \)$，其中 $k \( t \) = bb(E)_theta \( 1 - t \| cos theta \| \)_(+) \( 1 - t \| sin theta \| \)_(+)$。 函数 $k$ 单调不增，取值在 $\[ 0 \, 1 \]$，$k \( 0 \) = 1$，在 $\[ sqrt(2) \, oo \)$ 为零，且是 $2$-Lipschitz 的。偏差的双线性版本以此为核。

设实函数 $phi.alt$ 在黎曼球面上光滑，$H = - Delta_(bb(R)^2) phi.alt \/ \( 2 pi \)$，且 $\| H \( u \) \| lt.eq 10^5 \/ \( 1 + \| u \|^2 \)^2$。则 $integral H = 0$，$integral \| u \| thin \| H \( u \) \| thin d u < 10^6$，这里 $d u$ 是二维面积。确实，$phi.alt - phi.alt \( oo \) = O \( \| u \|^(- 1) \)$、$nabla phi.alt = O \( \| u \|^(- 2) \)$，由散度定理即得零积分，矩估计来自极坐标积分。对 $x$ 固定，有

#eqn([$ integral - log \| x - u \| thin H \( u \) thin d u = phi.alt \( x \) - phi.alt \( oo \) . $], "",71)

这是格林第二公式，应用于函数 $phi.alt - phi.alt \( oo \)$ 和 $- log \| x - u \|$，在大圆盘中挖去以 $x$ 为心的小圆盘。外圆周项由所列衰减趋零，内圆周上法向导数为小圆半径的倒数，函数本身的对数奇性乘周长趋零。

对 $r > 0$ 有

#eqn([$ integral_0^oo \( k \( r \/ l \) - k \( 1 \/ l \) \) frac(d l, l) = - log r . $], "",72)

可先截断到 $\[ e^(- b) \, e^b \]$ 再平移 $log l$ 后取极限。单调性说明绝对值积分为 $\| log r \|$。用 $integral H = 0$ 减去 $k \( 1 \/ l \)$ 项，可知全尺度上 $mu$ 与 $H thin d u$ 的网格双线性配对是 $integral phi.alt thin d mu$，此处只对有限支撑的零质量 $mu$ 使用此式。取两份 $H thin d u$ 时同样得到

#eqn([$ Q_(\( 0 \, oo \)) \( H thin d u \) = integral phi.alt H thin d u = frac(1, 2 pi) integral \| nabla phi.alt \|^2 thin d u = : cal(D) \( phi.alt \) . $], "",73)

换序由对数核的局部可积性、$H$ 的衰减及上述绝对值积分保证。整个论证不需要原子测度 $mu$ 的全尺度能量有限。

若 $parallel mu parallel_(upright(T V)) lt.eq 2$ 且 $J$ 包含 $\[ e^(- 90) \, e^90 \]$，则

#eqn([$ lr(|integral phi.alt thin d mu|) lt.eq sqrt(Q_J \( mu \) cal(D) \( phi.alt \)) + 10^(- 30) . $], "A1",74)

在 $J$ 上用柯西不等式。舍去的细尺度上，对固定 $x$ 的内积分绝对值至多 $2 pi l^2 parallel H parallel_oo$。粗尺度上减去 $k \( \| x \| \/ l \)$ 后至多是 $2 integral \| u \| \| H \( u \) \| thin d u \/ l$。两者分别对相应尺度积分，再乘 $2$，至多为 $2 \( pi 10^5 e^(- 180) + 2 dot.op 10^6 e^(- 90) \) < 10^(- 30)$。

=== 7.2 两个坐标中的同一个三角形
固定一个无穷处及一个组 $G$。把该组固定的点在两个坐标中都平移到零，组内圆心坐标为 $\( c \, 1 \/ c \)$，其中 $c eq.not 0$ 的分布是 $nu$。给定这样的圆心，以 $P_c$ 表示它的全部邻点的条件分布。若邻点坐标为 $\( z \, w \)$，则

#eqn([$ w = 1 \/ c + 1 \/ \( z - c \) \, #h(2em) u = z \/ c \, #h(2em) v = c w = u \/ \( u - 1 \) . $], "",75)

这里允许 $z = 0$，而边方程排除 $z = c$。与之比较的圆心坐标，经过相同归一化，为 $t = c' \/ c$ 和 $1 \/ t$，其中 $c'$ 独立地服从 $nu$。写 $e_c^2$ 为两个坐标在中央区内的网格偏差之和，即两组边缘分布之差的 $Q_J$ 之和。对典型 $c$，两个归一化网格的网长分别为 $g_0 e^(a - s)$ 和 $g_0 e^(s - a)$，其中 $a = - log \| c \|$。所以两个网长区间都包含 $\[ e^(- 90) \, e^90 \]$。相似变换不影响旋转平移平均，且尺度积分的测度正是 $d l \/ l$。

定义

#eqn([$ \( A \( u \) \, B \( u \) \, D \( u \) \) = frac(\( \| u \|^2 \, 1 \, \| u - 1 \|^2 \), \| u \|^2 + 1 + \| u - 1 \|^2) . $], "",76)

变换 $u mapsto u \/ \( u - 1 \)$ 交换 $B \, D$，变换 $t mapsto 1 \/ t$ 交换 $A \, B$。令 $s_c$ 是按 $\| c \|$ 从小到大排列的分位数。具体地，取 $s_c$ 在 $\[ 0 \, 1 \]$ 上均匀，把各个圆心按半径非减的次序分配到连续子区间，各区间长度为对应圆心质量。并列圆心可任意排序。于是 $c$ 的分布为 $nu$。令 $epsilon.alt_c = 1 - 2 s_c$，有 $\| epsilon.alt_c \| lt.eq 1$ 且 $bb(E) epsilon.alt_c^2 = 1 \/ 3$。下文给定 $c$ 选检验函数时也给定它的分位数。

=== 7.3 一个四次检验
对任一三元组 $\( A \, B \, D \)$ 写 $X = 3 A - 1 \, med Z = B - D$。定义 $O \, V$ 如下。矩阵的第 $j$ 行第 $i$ 项除以 $10^4$ 是 $X^i Z^j$ 的系数，下标从零开始，奇数行组成 $O$，偶数行组成 $V$。

#eqn([$ mat(delim: "(", 0, 47640, - 4970, - 2018, 1719; - 6136, 56533, 13558, - 41527, 0; 14908, - 6055, - 25210, 0, 0; 40675, - 33149, 0, 0, 0; 9741, 0, 0, 0, 0) . $], "",77)

采用 $phi.alt_z = O + epsilon.alt_c V \, med phi.alt_w = - O + epsilon.alt_c V$。从现在起 $O \, V$ 也记作三元组的函数。交换 $B \, D$ 时 $O$ 变号，$V$ 不变，所以在真实邻点上有 $phi.alt_z \( u \) = phi.alt_w \( v \)$。在比较分布上两者之差为

#eqn([$ F + epsilon.alt_c R \, #h(2em) F = O \( A \, B \, D \) - O \( B \, D \, A \) \, #h(2em) R = V \( A \, B \, D \) - V \( B \, D \, A \) \, $], "",78)

其中 $A \, B \, D$ 均取在 $t$ 处。互换 $A \, B$ 时 $F$ 不变而 $R$ 变号。

为应用 (A1)，令 $y = \( 2 u - 1 \) \/ sqrt(3)$，$omega = \( 2 Re y \, 2 Im y \, \| y \|^2 - 1 \) \/ \( 1 + \| y \|^2 \)$。直接计算得

#eqn([$ B = \( 1 - omega_3 \) \/ 3 \, #h(2em) A \, D = 1 \/ 3 + omega_3 \/ 6 med plus.minus med omega_1 \/ \( 2 sqrt(3) \) . $], "",79)

故 $X \, Z$ 是单位球面上沿正交方向的线性坐标，系数向量长度分别为 $1 \, 1 \/ sqrt(3)$。共形因子平方为 $12 \/ \( \| u \|^2 + 1 + \| u - 1 \|^2 \)^2$。对球面拉普拉斯有

#eqn([$ Delta \( X^i Z^j \) = i \( i - 1 \) X^(i - 2) Z^j + \( j \( j - 1 \) \/ 3 \) X^i Z^(j - 2) - \( i + j \) \( i + j + 1 \) X^i Z^j \, $], "",80)

系数为零的项省略。此式由球坐标下欧氏拉普拉斯减去径向部分得到。因次数至多四，拉普拉斯绝对值逐单项至多 $32$，而系数绝对值之和小于 $31$。乘上共形因子平方再除以 $2 pi$，两检验函数都满足 (A1) 的衰减界。

球面面积为 $4 pi$，均匀球面平均 $m_(i j) = bb(E) X^i Z^j$ 在一项为奇数时等于零，均为偶数时为

#eqn([$ m_(i j) = frac(\( i - 1 \) ! ! \( j - 1 \) ! !, 3^(j \/ 2) \( i + j + 1 \) ! !) . $], "",81)

约定 $\( - 1 \) ! ! = 1$。该式可对上面的拉普拉斯取平均，从 $m_00 = 1$ 归纳。二维狄利克雷积分在共形换元下不变，用分部积分、$bb(E) epsilon.alt_c^2 = 1 \/ 3$ 和上述有限求和式，得到

#eqn([$ bb(E)_c (cal(D) \( phi.alt_z \) + cal(D) \( phi.alt_w \)) & = 4 thin bb(E)_(upright("sphere")) \( - O Delta O - 1 / 3 V Delta V \)\
 & = 323051315641 / 11812500000 < 27.4 . $], "A2",82)

=== 7.4 下界中的平均非负项
给 $c'$ 也附加一个独立抽取的分位数。写 $delta = \| s_c - s_(c') \|$，$x = lr(|\| c' \|^2 - \| c \|^2|) \/ \( \| c' \|^2 + \| c \|^2 \)$，$h = sqrt(1 - x^2)$，$theta = arg \( c' \/ c \)$。把一对圆心按半径从小到大排列，互换两者相当于互换 $A \, B$。按两种次序平均，$F + epsilon.alt_c R$ 变为 $F + delta R$，后者取值在

#eqn([$ \( A \, B \, D \) = frac(\( 1 + x \, 1 - x \, 2 - 2 h cos theta \), 2 \( 2 - h cos theta \)) . $], "",83)

这也包括半径相同的情形，此时 $R = 0$。

使用下列非负有理数，未列出的系数为零。三元组表示 $\( j \, r \, 10^4 a_(j r) \)$，二元组表示 $\( 20 t \, 10^4 b_t \)$。

#eqn([$ \( 3 \, 2 \, 1791 \) \, med \( 3 \, 12 \, 4928 \) \, med \( 2 \, 8 \, 5113 \) \,\
\( 4 \, 8 \, 3172 \) \, med \( 5 \, 8 \, 1135 \) \, med \( 6 \, 8 \, 215 \) \,\
\( 5 \, 5350 \) \, med \( 11 \, 22739 \) \, med \( 20 \, 34752 \) . $], "",84)

所需的点态不等式为

#eqn([$ F + delta R med gt.eq med & 0.995 + sum_(j \, r) a_(j r) h^r cos \( j theta \)\
 & + sum_t b_t #scale(x: 120%, y: 120%)[\(] min \( delta \, t \) - t + t^2 - t^3 \/ 3 #scale(x: 120%, y: 120%)[\)] \( 2 x - x^2 \)\
 & + 1.2677 \( delta - 1 \/ 3 \) x \, #h(2em) F plus.minus R lt.eq 6.8 . $], "A3",85)

下一小节给出完整的有限核验方法。先说明各项平均的符号。取 $a = \| c \| \, b = \| c' \|$，则

#eqn([$ h = frac(2 a b, a^2 + b^2) = integral_0^oo \( sqrt(2) a e^(- a^2 v) \) \( sqrt(2) b e^(- b^2 v) \) thin d v . $], "",86)

对每个 $r$ 把此积分相乘 $r$ 次，角向期望即为一个模平方的积分，模内是 $e^(upright(i) j arg c)$ 乘以 $r$ 个第一因子之后对 $c$ 取平均。因此 $bb(E) h^r cos \( j theta \) gt.eq 0$。这里可用原来无序的独立抽样，因为余弦对交换不变。

$delta$ 的密度为 $2 \( 1 - delta \)$，故 $bb(E) min \( delta \, t \) = t - t^2 + t^3 \/ 3$，$bb(E) delta = 1 \/ 3$。给定 $delta$，两分位数从小到大可写为 $\( 1 - delta \) v \, delta + \( 1 - delta \) v$，其中 $v$ 均匀于单位区间。这由单位正方形上联合密度为一直接换元得到。对固定的 $v$，两分位数之间的区间随 $delta$ 增大而扩张。因 $x = tanh \| log \| c' \| - log \| c \| \|$，给定 $delta$ 的 $x \, 2 x - x^2$ 的条件均值都随 $delta$ 非减。两个非减函数的协方差非负，将两者在两次独立抽样中的差相乘再取平均即可。因此 (A3) 给出 $bb(E) \( F + epsilon.alt_c R \) gt.eq .995$。

另一方面，对典型 $c$，由 (A1) 在两坐标的应用和柯西不等式，

#eqn([$ bb(E)_(c') \( F + epsilon.alt_c R \) lt.eq e_c sqrt(cal(D) \( phi.alt_z \) + cal(D) \( phi.alt_w \)) + 2 dot.op 10^(- 30) . $], "",87)

非典型项由 (A3) 至多为 $6.8$，交换排序造成的符号变化不影响此界。对所有无穷处和组按其权重平均，典型项中用柯西不等式和 (A2)。多数标签的平移在概率差里抵消，故 $e_c^2$ 的全平均正是 $cal(E)_oo$。非典型项总权重至多 $2 tau$。这证明了 (A)，包括随机分组的情形。

=== 7.5 多项式证书的复算
这里给出 (A3) 的纯整数检验。令 $p \, y$ 在单位正方形内变化，写

#eqn([$ H = 1 + p^2 \, quad K = 1 - p^2 \, quad u = 2 y - 1 \, quad L' = 2 \( 2 H - K u \) . $], "",88)

代入 $x = 2 p \/ H \, med h = K \/ H \, med cos theta = u$，这覆盖了全部参数。此时 $A = \( 1 + p \)^2 \/ L' \, B = \( 1 - p \)^2 \/ L' \, D = 1 - A - B$。余弦倍角用 $T_0 = 1 \, T_1 = u \, T_(j + 1) = 2 u T_j - T_(j - 1)$。下界按 $delta$ 分段线性，取 $20 delta = 0 \, 5 \, 11 \, 20$ 四处即可。把左侧减去右侧，乘以 $10^4 dot.op 24000 H^12 \( L' \)^4$。所得四个整系数多项式在两个变量的次数分别至多 $32 \, 10$。另两个上界用 $6.8 - F plus.minus R$ 乘以 $10^4 \( L' \)^4$ 即可，次数至多 $8 \, 4$。乘数在整个正方形内为正。

下面列出足以从上述数据独立复算的算法。对多项式 $sum c_(i j) p^i y^j$，以 $m \, n$ 记两变量次数。由二项式公式，其在单位正方形上的 Bernstein 系数为

#eqn([$ B_(k l) = sum_(i lt.eq k \, thin j lt.eq l) frac(binom(k, i) binom(l, j), binom(m, i) binom(n, j)) thin c_(i j) . $], "",89)

每个基函数 $binom(m, k) p^k \( 1 - p \)^(m - k) binom(n, l) y^l \( 1 - y \)^(n - l)$ 非负。若系数尚有负数，则二分第二个变量，把两半分别线性换回单位区间并交换变量，重复检查。二分时每行 $\( b_0 \, dots.h \, b_n \)$ 的左半新行第 $i$ 项是 $2^(- i) sum_(j = 0)^i binom(i, j) b_j$，右半可先反转旧行，同样计算再反转。此变换也可由直接代入 $y \/ 2$ 验证。下表给出以系数全非负为唯一停止条件的结果。

#figure(
  align(center)[#table(
    columns: 3,
    align: (auto,right,right,),
    table.header([多项式], [叶矩形数], [最大二分深度],),
    table.hline(),
    [$20 delta = 0$], [9], [6],
    [$20 delta = 5$], [8], [5],
    [$20 delta = 11$], [11], [6],
    [$20 delta = 20$], [7], [4],
    [$6.8 - F + R$], [1], [0],
    [$6.8 - F - R$], [5], [4],
  )]
  , kind: table
  )

附带的 $mono("cert4.py")$ 做此运算，全部比较用整数或分数完成。作为另一种检验，$mono("cert4ind.py")$ 将正方形均分为 $8 times 8$ 个小方块，对每个方块用 $p = \( a + \( a + 1 \) t \) \/ \( 8 \( 1 + t \) \)$ 和 $y = \( b + \( b + 1 \) s \) \/ \( 8 \( 1 + s \) \)$，其中 $0 lt.eq a \, b lt.eq 7$ 为整数。清除正分母后，六个多项式各自的 $64 dot.op 33 dot.op 11 = 23232$ 个幂基系数均严格为正，后两式也乘上 $H^12$ 再齐次化到共同次数。整数插值的节点是 $t = 0 \, dots.h \, 32$ 和 $s = 0 \, dots.h \, 10$。对无穷远端点用连续性。两种检验还分别用球面梯度内积和球面拉普拉斯复算 (A2)。

=== 7.6 排除甲
若 $S lt.eq 230$，则由 (28) 有 $cal(E)_oo lt.eq .021$。可是 $sqrt(27.4 dot.op 0.021) + 13.6 \/ 80 + 2 dot.op 10^(- 30) < 0.995$，与 (A) 矛盾。因此以下只需处理乙。为方便统一比较，写

#eqn([$ S > 230 \, quad s_1 = S \/ 230 > 1 \, quad cal(E) + Delta_1 + Delta_2 lt.eq 0.193 s_1 \, quad L_s lt.eq .005 s_1 . $], "29",90)

== 8. 通过有序三元组恢复两种路径的比特变化
记 $D_i = Pr_i \( Y_e eq.not Y_(e') \)$，$d_i = integral_(cal(C)) D_i$，$d_(*) = max \( d_1 \, d_2 \)$。本节证明

#eqn([$ 0.35 d_i lt.eq sqrt(2 dot.op 0.35 d_i #scale(x: 120%, y: 120%)[\(] 1.25 cal(E)_(cal(C)) + 160 tau + 10^(- 6) #scale(x: 120%, y: 120%)[\)]) + Delta_(3 - i) + 0.7 . $], "30",91)

右侧出现另一种路径的截断损失。下面的论证解释这种交换。

=== 8.1 由网格能量估计径向分布
先在一个无穷处证明辅助结论。设 $lambda$ 是两个有限支撑概率分布之差，取原点作参考点，记 $F \( s \) = lambda { \| x \| < e^(- s) }$。设 $r - l gt.eq 200$，$J = \[ g_0 e^(- r) \, g_0 e^(- l) \]$。用第 7.1 节的网格能量，则

#eqn([$ R = integral_(l + 20)^(r - 20) F \( s \)^2 thin d s lt.eq Q_J \( lambda \) + 4 dot.op 10^(- 7) . $], "31",92)

记 $g = F upright(bold(1))_(\[ l + 20 \, r - 20 \])$。它是一个阶跃函数，忽略有限个端点，取右连续版本。总变差至多四，因为 $F$ 是两个单调函数之差，另有两次截断。对每个跃点 $t$，把跳跃量的相反数乘以半径 $e^(- t)$ 的均匀圆周概率测度，将所得测度相加，记作 $Lambda$。它的总质量为零，总变差范数至多四。圆周概率测度在 $x$ 的负对数势等于 $min \( - log \| x \| \, t \)$，在 $x = 0$ 取值为 $t$。这由 $\| z \| < 1$ 时 $log \| 1 - z \|$ 的幂级数逐项取角平均得到。模长等于一时可取径向极限，因为对 $1 \/ 2 lt.eq b lt.eq 1$ 有 $\| 1 - b e^(upright(i) theta) \|^2 gt.eq 1 - cos theta$，给出可积的对数控制。

于是 $Lambda$ 的势恰为 $integral_(- oo)^(- log \| x \|) g \( s \) thin d s$。确实，两式对 $- log \| x \|$ 有相同的分段导数，且在充分小的自变量处都为零。因此 $Lambda$ 与 $lambda$ 的全尺度网格配对为 $integral F g = R$，与自身的配对为 $integral g^2 = R$，因为 $Lambda { \| x \| < e^(- s) } = g \( s \)$ 几乎处处。这些等式可用第 7.1 节的核积分逐项验证。圆周对一个点及两圆周之间的对数奇性均绝对可积，由上面的角向估计可知。

被舍去的细尺度上，对固定 $x$，半径 $a$ 的圆周落入以 $x$ 为心、半径 $sqrt(2) L'$ 的圆盘内的比例至多为 $2 L' \/ a$，其中 $L'$ 为网长。事实上圆盘半径小于 $a$ 时，所截圆弧的半角至多为 $arcsin \( sqrt(2) L' \/ a \)$，其余情形上界平凡。用 $a gt.eq e^(- r + 20)$ 并积分到 $4 e^(- r)$，配对误差至多 $64 e^(- 20)$。粗尺度上减去 $k \( \| x \| \/ L' \)$，用 $a lt.eq e^(- l - 20)$ 和核的 Lipschitz 常数二，对 $L' gt.eq g_0 e^(- l)$ 积分，误差至多 $\( 16 \/ g_0 \) e^(- 20) lt.eq 6 e^(- 20)$。故 $R lt.eq sqrt(Q_J \( lambda \) R) + 70 e^(- 20)$，用算术几何平均不等式得到 (31)。这个证明允许原点为 $lambda$ 的原子。平移原点或用相反的尺度参数 $- s$，结论同样成立。

=== 8.2 同一条边的两个方向
先固定地方和窗口 $\[ l \, r \]$，并固定分组及第一条边 $e = p q$。如第 4 节，以星号表示截断到 $\[ l \, r \]$，写 $a = a_(e \, v)$，$A = a^(*)$。对给定 $i$，在第 $i$ 种分布中取第二条边，记其截断阶为 $B$。在第 $3 - i$ 种分布中另取第二条边，记该路径外侧的两个截断阶为 $u^(*) \, d^(*)$，重复时仍用原约定。对 $t > 0$ 写

#eqn([$ X \( t \) = Pr \( B > A + t \) \, quad Y \( t \) = Pr \( B < A - t \) \, quad U \( t \) = Pr \( u^(*) > A + t \) \, quad V \( t \) = Pr \( d^(*) < A - t \) . $], "",93)

这里的概率均只对各自的第二次抽取求取，$X \, Y$ 在本节是两个尾概率。令 $chevron.l thin dot.op thin chevron.r$ 表示按第一条边、分组取平均，再按 $alpha_v$ 对各地方求和，并在 $0 < t < oo$ 上积分。

有

#eqn([$ ⟨\( X - U \)^2 + \( Y - V \)^2⟩ lt.eq 1.25 cal(E)_(cal(C)) + 160 tau + 10^(- 6) . $], "32",94)

为看清两个分布的关系，先设 $i = 1$。以 $q$ 的坐标为参考点，第一种路径的新点服从 $M_q$ 对应的分布，第二种路径的新圆心服从 $N_G$ 对应的分布。以它们到 $q$ 的第一坐标距离小于 $e^(- s)$ 为事件，两个概率在 $s = A + t < r$ 时分别是 $X \, U$。以到 $q$ 的第二坐标距离小于 $e^s$ 为事件，概率在 $s = A - t > l$ 时分别是 $Y \, V$。当 $i = 2$ 时参考点改为 $p$，两个分布次序对调，仍是同一个能量。超出相应窗口的概率对都为零。严格不等式与非严格不等式之差只在有限多个阈值出现。有限处的事件是参考点所在的单个标签，故两个平方差积分由对应的 $cal(E)_(cal(C))$ 部分控制。平移多数标签的操作在概率差中抵消。

在无穷处，两坐标分别在 $\[ l + 20 \, r - 20 \]$ 上使用 (31)，可先估计整个内部区间，再限制到所需的一侧。说明如何恢复两端。第一坐标写 $s = A + t$。当 $l < s < l + 20$ 时，需 $A < l + 20$，按第一条边平均概率至多 $tau$。故这一段至多贡献 $20 tau$。当 $r - 20 < s < r$ 时，在 $s > A$ 的范围，记 $X_s \, U_s$ 为上述两分布的第一坐标圆盘概率，并把定义延拓到整个窗口内。对 $j = 1 \, 2 \, 3 \, 4$，$s' = s - 20 j$ 仍在内部区间。由单调性和 $0 lt.eq X_s \, U_s lt.eq 1$，

#eqn([$ \( X_s - U_s \)^2 lt.eq X_s + U_s^2 lt.eq X_s + \( X_(s') - U_(s') \)^2 + 2 X_(s') . $], "",95)

在此 $X_s \, X_(s')$ 对第一条边取平均后都至多为 $tau$，因为第二条边仍服从 $omega$，且 $s \, s' gt.eq r - 100$。对四个 $j$ 取平均，四个平移后的区间内部不交，故这一端至多贡献内部平方积分的四分之一加 $60 tau$。第二坐标用 $- s$ 同理。连同内部的两次误差，$1.25 dot.op 2 dot.op 4 dot.op 10^(- 7) = 10^(- 6)$，得到 (32)。

=== 8.3 反射和有序三元组
先证

#eqn([$ chevron.l \| U - V \| chevron.r lt.eq Delta_(3 - i) + log 2 . $], "32a",96)

固定第 $3 - i$ 种的整条路径。两个外侧指标在 $t$ 轴上都是由零开始的区间，其对称差长度为 $\| \( u^(*) - A \)_(+) - \( A - d^(*) \)_(+) \|$。若端点重复，这就等于 $\| r + l - 2 A \|$。对异端点，记另一条边的未截断阶为 $b$。不妨设 $a lt.eq b$，否则将两个坐标互换，取反实轴及窗口，截断损失和对称差长度都不变。若 $u lt.eq a$，则 $d = a + b - u gt.eq b$，两段都为空。否则置 $z = u - a > 0$，$g = b - a gt.eq 0$。当 $z lt.eq g$ 时对称差长度至多 $z$。当 $z > g$ 时，$u gt.eq a \, d lt.eq a$，长度为 $\| u^(*) + d^(*) - 2 A \|$，至多是本地方的截断损失加 $g$。所以在截断损失以外需付至多 $min \( z \, g \)$。在有限处 $u > a$ 迫使 $g = 0$。在无穷处，若 $g > log 2$，较长的跳跃长度超过另一跳的两倍，故 $z < log 2$。其余情形 $g lt.eq log 2$。取期望并积分即得 (32a)。

令 $R_i = chevron.l \( X - Y \)^2 chevron.r$。给定本种分布的中间圆心或组，$A \, B$ 为同分布独立抽取，再作第三次独立抽取得 $C$。展开平方并对 $t$ 积分，相当于对下式取平均，

#eqn([$ "sgn" \( \( B - A \) \( C - A \) \) min \( \| B - A \| \, \| C - A \| \) . $], "",97)

将三个数排好序，两个连续间距记为 $g_1 \, g_2$。在三个位置分别选取 $A$ 所得三项之和是 $g_1 + g_2 - min \( g_1 \, g_2 \) = max \( g_1 \, g_2 \)$，有相等值时公式仍成立。下面证明比直接用极差的一半稍强的估计，

#eqn([$ R_i gt.eq 0.35 d_i . $], "32b",98)

为此固定中间圆心或组及地方，对同一截断阶作 $n_0 = 64$ 次独立抽取，排序得 $x_0 lt.eq dots.h.c lt.eq x_63$。记样本内各三元组中相邻间距的较大者之和为 $M_3$，各无序对绝对差之和为 $M_2$。对每一对端点 $i' < j$，指定一个整数 $i' lt.eq r_(i' j) < j$。对于 $i' < k' < j$，当 $k' lt.eq r_(i' j)$ 时用 $x_j - x_(k')$ 下界较大间距，否则用 $x_(k') - x_(i')$。对每个 $i' < h lt.eq j$，这样选取的间距中包含 $x_h - x_(h - 1)$ 的共有

#eqn([$ j - i' - 1 - \| h - 1 - r_(i' j) \| $], "",99)

个，因为没有包含它的正是截断位置 $r_(i' j)$ 与 $h - 1$ 之间的那些中间下标。对端点求和，设所得系数为 $V_h$。$M_2$ 中该间距的系数为 $h \( n_0 - h \)$。下面的整数运算给出所需的 $r_(i' j)$ 以及所有系数的检验，可直接用 Python 3 复算。

```python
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
```

故逐样本有 $M_3 gt.eq 0.35 \( n_0 - 2 \) M_2$，排序时遇到相等值不改变结论。取期望并用 $3 binom(n_0, 3) = \( n_0 - 2 \) binom(n_0, 2)$，得三次独立抽取的较大间距期望的三分之一至少为两次抽取绝对差均值的 $0.35$ 倍。最后用 $integral_(cal(C)) \| Y_e - Y_(e') \| = sum_v alpha_v \| a^(*) - b^(*) \|$ 并取平均即为 (32b)。

另一方面，把 $X - Y$ 写成 $\( X - U \) - \( Y - V \) + \( U - V \)$，乘以 $X - Y$，用 (32)、(32a)、柯西不等式及 $\| X - Y \| lt.eq 1$ 得

#eqn([$ R_i lt.eq sqrt(2 R_i \( 1.25 cal(E)_(cal(C)) + 160 tau + 10^(- 6) \)) + Delta_(3 - i) + 0.7 . $], "",100)

右侧除以 $R_i$ 对正自变量递减，故可将两侧的 $R_i$ 同时换成较小的 $0.35 d_i$。若 $d_i = 0$ 结论平凡。这就证明了 (30)。

=== 8.4 合并误差
写 $x = cal(E)_(cal(C)) \/ s_1 in \[ 0 \, 0.193 \]$，则 $Delta_(3 - i) \/ s_1 lt.eq 0.193 - x$。由 (30) 及 $s_1 > 1$，$R = 0.35 d_i \/ s_1$ 满足

#eqn([$ R lt.eq sqrt(2 R \( 1.25 x + 0.020001 \)) + 0.193 - x + 0.7 . $], "",101)

取 $R' = 0.35 dot.op 4.7$。在 $R = R'$ 时右侧关于 $x$ 递增，因根号项的导数在 $x = 0.193$ 时仍大于一。取右端点后，上式右侧严格小于 $R'$。右侧除以 $R$ 对正 $R$ 递减，所以

#eqn([$ d_(*) < 4.7 s_1 . $], "32c",102)

== 9. 大部分少数质量在尾部
在中央的单个网格上，写 $delta_0 = bb(E)_omega lambda_e^(upright(l o s s))$，以 $Z_1$ 表示第一种路径两端在两个坐标上标签都相等的概率。我们证明

#eqn([$ f lt.eq 7 Z_1 + 12 \( D_1 + delta_0 \) . $], "33",103)

在每个圆心，用较多的比特预测其邻边比特。预测错误或 $lambda_e^(upright(l o s s)) = 1$ 的边称为坏边。给定圆心，若较少比特占比为 $b_0 lt.eq 1 \/ 2$，则 $b_0 lt.eq 2 b_0 \( 1 - b_0 \)$，平均后预测错误概率至多 $D_1$，故坏边质量至多 $e = D_1 + delta_0$。把两种预测值重命名，使预测为一的圆心边缘质量 $y lt.eq 1 \/ 2$。则 $f lt.eq y + D_1$。下文所谓比特零对应的坐标，指对预测零且正确的好边应当相等的坐标。

在上述坐标上，对每一标签 $j$，令 $U_j$ 为有此标签的所有点，$V_j$ 为有此标签且预测为零的所有圆心。记其合计选择权重为 $s_j$，$sum_j s_j lt.eq 1$。令 $p_j$ 是从预测一的圆心连至 $U_j$ 的好边质量。给定圆心 $q$ 的相应条件质量记为 $p_(q j)$，预测零时置零。来自同一个预测一的圆心、进入同一个 $U_j$ 的两个好邻点，两坐标都相等。故

#eqn([$ parallel p parallel_2^2 = sum_j \( bb(E)_kappa p_(q j) \)^2 lt.eq y thin bb(E)_kappa sum_j p_(q j)^2 lt.eq y Z_1 . $], "34",104)

跨越 $U_j union V_j$ 这一割的好边质量恰为 $p_j$，因为预测零的好边必在同一标签内。令 $e_j$ 为坏边的跨越质量，则 $e_j lt.eq e$，$sum e_j lt.eq 2 e$。由 (2)，

#eqn([$ p_j + e_j gt.eq \( 1 - rho \) g \( s_j \) . $], "35",105)

=== 9.1 所有类的选择权重都不超过一半
此时 $g \( s \) gt.eq s \( 1.2 - s^gamma \)$，因为 $\( 1 - \( 1 - s \)^(1 + gamma) \) \/ s$ 在 $0 < s lt.eq 1 \/ 2$ 上非增，在右端大于 $1.2$。有

#eqn([$ 9 s \( 1.2 - s^gamma \)^2 gt.eq s^gamma - 0.14 #h(2em) \( 0 lt.eq s lt.eq .5 \) . $], "36",106)

给出精确核算方法。令 $x = s^gamma lt.eq 0.8$。$x lt.eq 0.14$ 时显然，否则 $s = x^3 x^(1 \/ 33) gt.eq .94 x^3$，因为 $0.94^33 < 0.14$。对

#eqn([$ P \( x \) = 8.46 x^3 \( 1.2 - x \)^2 - x + 0.14 $], "",107)

取区间 $\[ a \, b \] = \[ 0.14 \, 0.22 \]$ 及 $\[ 0.22 \, 0.8 \]$。令 $x = a + \( b - a \) t$。将 $P$ 写成 $sum_(i = 0)^5 h_i binom(5, i) t^i \( 1 - t \)^(5 - i)$。由二项式公式，

#eqn([$ h_i = sum_(j = 0)^i binom(i, j) / binom(5, j) \( b - a \)^j thin P^(\( j \)) \( a \) \/ j ! . $], "",108)

在两个区间上 $10^3 \( h_0 \, dots.h \, h_5 \)$ 的逐项向下取整依次为 $\( 26 \, 18 \, 12 \, 8 \, 6 \, 6 \)$ 和 $\( 6 \, 6 \, 109 \, 283 \, 249 \, 33 \)$。每项非负即证 (36)。

所有预测零的好边均在各 $U_j times V_j$ 内，故由 (1) 得

#eqn([$ 0.5 - e - rho lt.eq sum_j s_j^(1 + gamma) . $], "",109)

由 (36) 乘 $s$ 再加总，并用 $sum s_j lt.eq 1$，得

#eqn([$ parallel p parallel_2 + sqrt(2) e gt.eq \( 1 - rho \) parallel \( g \( s_j \) \)_j parallel_2 gt.eq \( 1 - rho \) sqrt(\( 0.359 - e \)_(+) \/ 9) . $], "",110)

第一式用 (35) 及 $sum e_j^2 lt.eq 2 e^2$。当 $e lt.eq .1$ 时用 $sqrt(1 - x) gt.eq 1 - x$ 得 $parallel p parallel_2 + 2 e gt.eq .199$。因此 $y lt.eq 2.55 \( parallel p parallel_2 + 2 e \)$。若 $e > 0.1$，直接有 $y lt.eq 5 e$。

=== 9.2 有一个类的选择权重大于一半
取该类 $j$，令 $a = 1 - s_j < 0.5$。圆心侧不在 $V_j$ 中的质量 $r$ 至少为 $y$。其中的边或者跨割，或者落在补矩形中，故由 (1)，

#eqn([$ \( 1 - eta \) y lt.eq \( 1 - eta \) r lt.eq p_j + e + a^(1 + gamma) . $], "",111)

$g$ 关于 $1 \/ 2$ 对称、凹，在 $\[ 0 \, 0.5 \]$ 非减且 $g \( 0.4 \) > 0.197$。当 $0.4 lt.eq a < 0.5$ 时，由 (35) 和 $y lt.eq .5$ 得 $y lt.eq 2.55 \( p_j + e \)$。当 $a < 0.4$ 时，$g \( a \) gt.eq \( a \/ 0.4 \) g \( 0.4 \)$，故 $a^(1 + gamma) lt.eq \( 0.4^(1 + gamma) \/ 0.197 \) g \( a \)$，其中 $0.4^(1 + gamma) < 0.296$。代回也得 $y lt.eq 2.55 \( p_j + e \)$，包括 $a = 0$。

两种情形合并并用 (34)，

#eqn([$ y lt.eq 2.55 sqrt(y Z_1) + 5.1 e lt.eq y \/ 2 + \( 2.55 \)^2 Z_1 \/ 2 + 5.1 e . $], "",112)

与 $f lt.eq y + D_1$ 合用即 (33)。

=== 9.3 积分
在任一种路径中，若两条边比特相同，且均保有所需的相等关系，则外侧在相应坐标上相等。因此外侧两标签同时不同的概率至多为 $D_i + 2 delta_0$。$Phi$ 是双重相等指标减去双重不同指标，第二种路径的双重相等指标非负，故由 $L_s$ 的定义和 (8)，

#eqn([$ integral_(cal(C)) Z_1 lt.eq L_s + d_1 + d_2 + 4 dot.op .92 . $], "",113)

代入 (33)，由 (8)、(29)、(32c) 得

#eqn([$ S_(cal(C)) lt.eq 26 d_(*) + 7 L_s + 40 dot.op 0.92 < 160 s_1 \, #h(2em) S_(cal(R)) > 70 s_1 . $], "37",114)

== 10. 由尾部得到大量合用的旋转
设

#eqn([$ H_y = integral_(cal(R)) I_y \, #h(2em) C_e = integral_(cal(R)) I_p I_q \, #h(2em) A_P = bb(E)_mu H_p \, #h(2em) A_Q = bb(E)_kappa H_q . $], "",115)

由 (9)、(12)、(29)，$I_(cal(R)) lt.eq 4 tau$，$c_(cal(R)) lt.eq .039 S_(cal(R)) + 80 tau$。多数坐标上的 $b_(p q)$ 与 $\| Y_e - zeta \|$ 相差至多 $xi_e$。由 (14) 之前的两顶点不等式，得

#eqn([$ S_(cal(R)) - I_(cal(R)) lt.eq A_P + A_Q lt.eq S_(cal(R)) + 2 c_(cal(R)) + I_(cal(R)) < 2 S . $], "38",116)

=== 10.1 每个端点共用的势
定义 $U_(p \, v) = - integral_(cal(R) \, v) \( 1 - 2 zeta \) I_p$。对第一种路径 $p$---$q$---$r$，写 $e = p q \, e' = r q$，旋转 $lambda = d_e \/ d_(e')$，定义

#eqn([$ T_(p r) = 1 / 2 sum_v alpha_v \| U_(p \, v) - U_(r \, v) \| \, #h(2em) E_(p r) = sum_v alpha_v lr(|log \| lambda \|_v - U_(p \, v) + U_(r \, v)|) . $], "",117)

$E_(p r)$ 允许依赖见证 $q$，但势 $U_(p \, v)$ 与它无关。在未列出的有限处势取零，边比值模为一。每个地方，$integral \( Y_e - Y_(e') \) thin d s = a - b$。在尾部用 $\( 1 - 2 zeta \) \( I_p + I_q \)$ 近似 $Y_e - zeta$，误差绝对值至多 $2 I_p I_q + xi_e$。两条边相减后圆心项消去。中央部分两个阶跃是嵌套的，故

#eqn([$ E_(p r) lt.eq integral_(cal(C)) \| Y_e - Y_(e') \| + 2 C_e + 2 C_(e') + F_e + F_(e') \, #h(2em) bb(E)_1 E_(p r) lt.eq d_(*) + 4 c_(cal(R)) + 2 I_(cal(R)) . $], "39",118)

=== 10.2 两侧质量及每条路径的势差下界
定义非负路径代价

#eqn([$ B_0 = 1 / 2 (K \( e \) + K \( e' \) + frac(F_e + F_(e'), 2) + integral_(cal(C)) #scale(x: 120%, y: 120%)[\(] \| Y_e - Y_(e') \| + lambda_e^(upright(l o s s)) + lambda_(e')^(upright(l o s s)) #scale(x: 120%, y: 120%)[\)]) . $], "",119)

适用于两种分布。在两端互异时，由 (13) 得 $integral_(cal(R)) D_(+) lt.eq B_0$。这是因为恢复中央入射得分时由 (8)--(9) 可付 $\( F_e + F_(e') \) \/ 2$，中央外侧负得分要求比特相异或至少一条边失去应有的相等关系。由 (8)--(9)、(13) 和 (32c)，

#eqn([$ bb(E)_i B_0 lt.eq 8.25 tau \/ 600 + I_(cal(R)) \/ 2 + d_(*) \/ 2 + 0.92 lt.eq 3.271 s_1 . $], "40",120)

在第二种路径中，取 $tilde(B) = B_0$，唯独端点重复时改为 $H_p$，此处 $p$ 是中间点。两端互异时用 $b_(q q') lt.eq I_q + I_(q')$，重复时用 $b_(p q) lt.eq I_p + I_q$，总有

#eqn([$ tilde(B) gt.eq 1 / 2 integral_(cal(R)) \( b_(p q) + b_(p q') \) - H_q - H_(q') . $], "",121)

重复时的额外代价期望至多 $\( J \/ d_P \) A_P$，故

#eqn([$ A_Q gt.eq frac(S_(cal(R)) - I_(cal(R)) - 3.271 s_1 - \( J \/ d_P \) A_P, 2) . $], "41",122)

回到第一种路径。在任一网格上，

#eqn([$ max \( b_(p q) \, b_(r q) \) gt.eq b_(p r) + I_q - I_p I_q - I_r I_q . $], "",123)

外侧不同至少要求一条边不同，且最后三个指示量之和为正只能在 $q$ 独自错过主标签时发生，这时外侧相同而两边均不同。把两倍的最大值写成和加绝对差，得到

#eqn([$ 2 I_q lt.eq \| b_(p q) - b_(r q) \| + 2 I_p I_q + 2 I_r I_q + 2 D_(+) . $], "",124)

右端首项至多 $\| Y_e - Y_(e') \| + xi_e + xi_(e')$。在尾部积分，并用 (40) 之前的逐路径估计。对异端点路径令

#eqn([$ Y_0 & = H_q - C_e - C_(e') - \( F_e + F_(e') \) \/ 2 - B_0 \,\
Y_1 & = Y_0 - C_e - C_(e') - \( F_e + F_(e') \) \/ 2 . $], "",125)

对重复路径置 $Y_0 = Y_1 = 0$。由刚才的计算、$B_0 gt.eq 0$，以及对 (14) 积分所得的 $B_0$ 下界，同时有

#eqn([$ Y_0 lt.eq 1 / 2 integral_(cal(R)) \| Y_e - Y_(e') \| \, #h(2em) Y_0 lt.eq H_q \, #h(2em) Y_0 lt.eq \( H_p + H_r \) \/ 2 . $], "42",126)

再用 (39) 的逐地方估计，只取尾部。对每个地方，两个阶跃之差不变号，因此其在尾部的积分取绝对值，等于绝对值在尾部的积分，即使尾部不连通也成立。由反三角不等式，

#eqn([$ T_(p r) gt.eq 1 / 2 integral_(cal(R)) \| Y_e - Y_(e') \| - C_e - C_(e') - \( F_e + F_(e') \) \/ 2 gt.eq Y_1 $], "",127)

在两端互异时成立。重复路径上 $T_(p r) = Y_1 = 0$。由 (40)，重复路径上扣掉的 $H_q$ 的均值至多为 $eta A_Q$，故

#eqn([$ bb(E)_1 Y_1 gt.eq A_Q - 4 c_(cal(R)) - 2 I_(cal(R)) - 3.271 s_1 - eta A_Q . $], "43",128)

=== 10.3 截断势差，取得正质量
这里要排除均值完全由极少数超高路径支撑的可能性。置 $M = 10^16 S$，$T_c = min \( T_(p r) \, M \)$。对 $t gt.eq M \/ 2$，取 $H_p > t$ 和 $H_q > t$ 的顶点集，边缘质量和写为 $D \( t \)$。由 (38) 和 Markov，

#eqn([$ D \( t \) lt.eq 4 dot.op 10^(- 16) \, #h(2em) Pr_omega \( H_p > t \, H_q > t \) lt.eq 10^(- 5) D \( t \) $], "",129)

后一式由 (2) 而来。由 (42)，

#eqn([$ Y_0 lt.eq min \( H_q \, H_p \) + min \( H_q \, H_r \) . $], "",130)

确实对任意非负 $a \, b \, c$ 有 $min \( a \, \( b + c \) \/ 2 \) lt.eq min \( a \, b \) + min \( a \, c \)$。把 $M$ 平分到两项，再对超水平集积分，得

#eqn([$ bb(E)_1 \( Y_0 - M \)_(+) lt.eq 2 integral_(M \/ 2)^oo Pr_omega \( H_p > t \, H_q > t \) thin d t lt.eq 2 dot.op 10^(- 5) \( A_P + A_Q \) < 0.00004 S . $], "",131)

这里不需要点和圆心独立。因 $T_c gt.eq Y_1 - \( Y_0 - M \)_(+)$，由 (39)、(41)、(43)，

#eqn([$ bb(E)_1 \( T_c - 1.05 E_(p r) \) med gt.eq med & 0.5 S_(cal(R)) - 8.2 c_(cal(R)) - 4.6 I_(cal(R))\
 & - \( 1.5 dot.op 3.271 + 1.05 dot.op 4.7 \) s_1 - 1 / 2 \( J \/ d_P \) A_P - eta A_Q - 0.00004 S\
> med & 2.5 s_1 . $], "",132)

最后一步使用 (12)、(37)、(38)。具体地，$0.5 - 8.2 dot.op 0.039 = 0.1802$，$S_(cal(R)) > 70 s_1$，常数损失至多 $8.2 dot.op 80 tau + 4.6 dot.op 4 tau$。重复项之和小于 $10^(- 98) S$。

该随机变量至多为 $10^16 S$，所以它至少为 $0.007 S$ 的概率大于 $10^(- 19)$，否则其均值至多为 $0.008 S < 2.5 s_1$。这些路径必有互异端点。把 $T_c in \[ 0 \, M \]$ 按宽度 $0.001 S$ 分箱，采用左闭右开区间，末端 $M$ 可单列。至多 $10^19 + 1$ 箱中，存在左端点为 $b S$ 的一箱，其中满足上述条件的路径总概率至少为

#eqn([$ u_0 = 10^(- 40) . $], "",133)

把这些路径称为成功路径。统一有

#eqn([$ T_(p r) gt.eq b S \, #h(2em) E_(p r) lt.eq E_0 := \( b - 0.006 \) S \/ 1.05 \, #h(2em) b S > 0.85 + 1.05 E_0 . $], "44",134)

其中 $b gt.eq 0.006$，末式用了 $0.006 S > 0.85$。

== 11. 两次选择公共列，允许行点落在曲线上
固定一个数域 $K$ 的复嵌入。往下取

#eqn([$ r = 500000 \, #h(2em) D = 2 r thin 2^r < 10^152000 \, #h(2em) u = u_0 = 10^(- 40) . $], "",135)

以第 10 节的成功路径的首点为行点，末点为列点。行、列两侧都用原图的点侧 $P$。点和圆心的两坐标在各自的一侧分别单射。把点和圆心代入多项式时都指特化后的坐标。称一组行点能检测总次数 $D$，若在它们上面消失的总次数至多 $D$ 的复二元多项式只有零多项式。

=== 11.1 曲线的初等事实
若两个非零复二元多项式 $F \, G$ 的总次数分别为 $a \, b gt.eq 1$，又互素，则公共零点数至多 $2 a b$。这里可以用稍弱于贝祖定理的初等证明。作可逆复线性换元，使两个多项式关于第二个变量的首项系数都是非零常数。只需避开两个最高次齐次部分的有限多个射影零方向。关于第二变量的 Sylvester 行列式是第一变量的非零多项式。确实，把第一变量视作有理函数域的参数，互素性由高斯引理保持。行列式非零等价于映射 $\( U \, V \) mapsto U F + V G$ 在 $deg_2 U < b \, deg_2 V < a$ 的空间上单射，由互素可知。行列式的每项用到 $b$ 个 $F$ 的系数和 $a$ 个 $G$ 的系数，所以次数至多 $2 a b$。投影到第一变量的每个公共零点都使此行列式为零，这是因为此时像空间只含在给定第二坐标处消失的多项式。每个纤维只有有限个根。因此公共零点集有限。再选一次坐标，还要求不同公共零点有不同第一坐标，即再排除有限多个方向，重复行列式估计就给出所述上界。若有非零常数多项式，则公共零点集为空。

对任何总次数 $a$ 的非零多项式 $F$，至多 $a$ 个圆心的代数曲线

#eqn([$ \( z - z_q \) \( w - w_q \) - 1 = 0 $], "",136)

被它整个包含。将 $w = w_q + 1 \/ \( z - z_q \)$ 代入并乘以 $\( z - z_q \)^a$ 得到次数至多 $2 a$ 的一元多项式。若恒零，该曲线的不可约方程整除 $F$，这是因为它关于 $w$ 是本原的一次式，可用高斯引理。不同圆心的方程互不相伴。否则该曲线上至多 $2 a$ 个点在 $F = 0$ 上。这给出一个随后的条件概率估计，对任一指定首点 $p$ 和第一种路径分布抽到的末点 $p'$，

#eqn([$ Pr \[ F \( p' \) = 0 divides p \] lt.eq a \/ d_P + 2 a \/ d_Q . $], "C1",137)

第一项计入抽到例外圆心的概率，第二项用每个其余圆心的度下界。这里 $F \( p' \)$ 表示在 $\( z_(p') \, w_(p') \)$ 的值。

=== 11.2 在一条曲线上识别分支
设 $C \( z \, w \)$ 不可约，总次数 $a lt.eq D$，且关于两个变量的次数均为正。令 $F_j = \( z - b_j \) \( w - b'_j \) \( \( z - b_j \) \( w - b'_j \) - 4 \)$。按顺序选择列 $\( b_j \, b'_j \)$，遵循下列限制。

- 列点不在 $C = 0$ 上。
- 弃去使 $C \( b_j \, w \)$ 的次数降低或有重根的 $b_j$。至多 $a + 2 a^2$ 个横坐标被弃去，因为要排除关于 $w$ 的首项系数的根和 $C = C_w = 0$ 的投影。特征为零且 $deg_w C > 0$，所以 $C_w$ 非零并与 $C$ 互素。
- 弃去先前选过的横坐标和每个 $C = F_i = 0$（$i < j$）的横坐标投影。归纳地，各 $F_i$ 不被 $C$ 整除，故这一步至多去掉 $\( 1 + 8 a \) \( j - 1 \)$ 个横坐标。

为证归纳断言并检验独立性，取 $C \( b_j \, w_0 \) = 0$ 的任一根。此时 $w_0 eq.not b'_j$ 且 $C_w \( b_j \, w_0 \) eq.not 0$。在 $C$ 的函数域中，以 $z = b_j + t$ 和局部解析分支 $w = w \( t \)$ 考察 $t = 0$ 的消失阶。用复隐函数定理可作此代入，也可逐次确定 $w \( t \)$ 的形式幂级数系数，每次新系数的乘数为 $C_w \( b_j \, w_0 \)$。它给出函数域向 $bb(C) \( \( t \) \)$ 的嵌入。事实上，若多项式 $G$ 与 $C$ 互素，则在 $bb(C) \( z \) \[ w \]$ 中能写出 $A C + B G = 1$，而 $bb(C) \( z \)$ 在该代入下嵌入洛朗级数域，所以 $G$ 不可能在分支上恒零。在这里 $F_j$ 的阶恰为 $1$，而较早的 $F_i$ 的阶为零。任一非空子积取其最后一个下标的分支，即可看出子积不是平方。

若一组行点中有多于 $2 D^2$ 个不同点在 $C = 0$ 上，则任何在这些点消失的总次数至多 $D$ 的多项式在 $C$ 的函数域中为零，仍由上面的公共零点估计得到。因此我们在后一节的行列式论证中可以把 $bb(C) \( z \, w \)$ 换成这条曲线的函数域。排序选择给出平方根独立性，且若无分母的系数在域内为零，则相应多项式属于理想 $\( C \)$，所以在所留每一行都为零，奇异行点也包括在内。

=== 11.3 选择步骤
设第 10 节的成功路径集合已经给定，其概率至少为 $u$。只要存在一条成功路径，就把对应的首末对标记。根据第 2 节，首点原子质量至多 $k^8 \/ N$，给定首点后一切异点的原子质量至多 $k^4 \/ N$，成功路径两端必异，且 $u \/ 4 gt.eq 1 \/ k$。这里

#eqn([$ D \/ d_P + 2 D \/ d_Q + \( D + 2 D^2 + \( 1 + 8 D \) r + r \) k^4 \/ N & < u \/ 4 \,\
N \/ k^(9 + 10 r) & > 4 D^3 . $], "C2",138)

确实，$2^100 < 10^31$，更精确地 $2^1000 < 10^302$，故 $D < 10^152000$。由 $d_Q gt.eq 10^190000$，$2 D \/ d_Q < 2 dot.op 10^(- 38000)$。另两项之和至多 $10^304002 k^(4 - L)$，因 $d_P gt.eq N \/ k^4$。第二式由 $L > 9 + 10 r + 1$，$k gt.eq 10^20000000$ 立即得到。以下两次选择各有至多 $r$ 步。

取条件成功率至少 $u \/ 2$ 的首点，其总质量至少 $u \/ 2$，故至少有 $N \/ k^9$ 个这样的行点。每一步每个保留行点在排除禁用列后，仍有至少 $u \/ 4$ 的条件成功率。第一轮只禁用已经选取的列。第二轮另按曲线限制禁用列，所失至多 (C2) 的第一式左边，依据是 (C1) 和单点原子界。给定首点时只对不同于它的单一列使用 $k^4 \/ N$ 的上界。等于它的列不可能成功，因此禁用这列不会损失成功概率。因而每个保留行点至少有 $N \/ k^5$ 个可用的标记列。列数不超过 $N$，按平均可选一个列，保留至少 $k^(- 5)$ 比例的行，与它都形成标记对。

第一轮选到 $r$ 列后，若所留行点检测总次数 $D$，选择完成。否则有一个次数不超过 $D$ 的非零多项式在这些点上消失，分解后某个不可约因子 $C$ 的零集包含至少 $1 \/ D$ 比例的所留行点。保留这些行点，取消第一轮的列。每个保留行点仍有原来的条件成功率下界。两坐标单射且余下行点至少两个，所以 $C$ 不可能只含一个变量。进行第二轮，最终至少有 $N \/ \( D k^(9 + 10 r) \) > 2 D^2$ 个行点。上一小节的结论适用。每个标记位置可以单独选一个成功见证。

== 12. 通过带符号的单项式同时估计多个势差
本节给出一个独立的代数引理。它沿用 \[S，§7\] 的独立平方根及 \[S，附录 A.11\] 的行列式乘积思想，改用多列和一系列递增的行空间。这里的“行”和“列”指旋转表，与网格无关。

记第 11 节选出的行点为 $\( z_i \, w_i \)$，列点为 $\( b_j \, b'_j \)$，$1 lt.eq j lt.eq r = 500000$。为每一对选取一条成功路径，记路径旋转为 $lambda_(i j)$。两跳为 $d \, d'$ 时 $\( d - d' \) \( d^(- 1) - \( d' \)^(- 1) \) = 2 - d \/ d' - d' \/ d$。由 (4) 和 (44)，

#eqn([$ lambda_(i j) + lambda_(i j)^(- 1) = L_j \( z_i \, w_i \) \, #h(2em) L_j \( z \, w \) = 2 - \( z - b_j \) \( w - b'_j \) \, $], "",139)

#eqn([$ log \| lambda_(i j) \|_v = U_(i \, v) - V_(j \, v) + epsilon.alt_(i j v) \, #h(2em) sum_v alpha_v \| epsilon.alt_(i j v) \| lt.eq E_0 . $], "",140)

这里 $U_(i \, v) \, V_(j \, v)$ 分别是第 10.1 节中行、列端点的势。本节将证明

#eqn([$ min_(i \, j) T_(i j) lt.eq 0.85 + 1.05 E_0 \, #h(2em) T_(i j) = 1 / 2 sum_v alpha_v \| U_(i \, v) - V_(j \, v) \| . $], "D",141)

=== 12.1 从有限行关系到函数域恒等式
若第一轮就完成选择，取基域为 $bb(C) \( z \, w \)$。若用到第二轮，取基域为 $bb(C) \[ z \, w \] \/ \( C \)$ 的分式域。两者都在其上取 $s_j^2 = F_j = L_j^2 - 4$，置 $X_j = \( L_j + s_j \) \/ 2$，于是 $X_j^(- 1) = \( L_j - s_j \) \/ 2$。对于任一非空下标集，所对应 $F_j$ 的乘积都不是平方。曲线情形由第 11.2 节已证。全平面情形，$F_j = \( z - b_j \) \( w - b'_j \) \( \( z - b_j \) \( w - b'_j \) - 4 \)$ 在 $z - b_j$ 处的重数为一，而其他 $F_k$ 在该处的重数为零，因 $b_k eq.not b_j$。这就给出了一个奇重数。

逐一添加平方根后，尚未添加的根号内任一非空子积仍不是平方。若在添加 $s_j$ 这一步子积 $P$ 变成 $\( a + b s_j \)^2$，其中 $a \, b$ 属于前一域，由 $s_j$ 在前一域外可知 $2 a b = 0$，于是 $P$ 或 $P F_j$ 在前一域为平方，矛盾。因此所有 $product_(j in J) s_j$ 构成基，且可独立改变各平方根符号，所得映射都是域自同构。

对任意 $a in { - 1 \, 0 \, 1 }^r$ 记 $X^a = product_j X_j^(a_j)$。若一个复线性组合 $sum_a c_a X^a$ 在每个行点按 $s_j = lambda_(i j) - lambda_(i j)^(- 1)$ 代入都等于零，则该组合在函数域恒等于零。为此，将上述组合视作 $z \, w \, s_j$ 的多项式，其负次幂写成 $\( L_j - s_j \) \/ 2$。将 $2^r$ 个变号后的组合相乘，乘积对每个 $s_j$ 都是偶多项式，再代入 $s_j^2 = F_j$。由于给 $z \, w$ 权一、$s_j$ 权二时每个因子的权次数至多 $2 r$，得到的二元多项式总次数至多 $D$。它在所有行点消失，所以在所取基域中恒为零，第二轮的情形用第 11.2 节的交点估计。函数域无零因子且变号可逆，原组合恒为零。反过来，这种无分母表达式的函数域恒等式可在任意行点代入，因为按 $s_j^2 = F_j$ 化为基后，各多项式系数在基域中为零。在全平面情形它们恒零，在曲线情形它们属于理想 $\( C \)$。即使某行是奇异点或有 $s_j = 0$，这一论证照样成立。

=== 12.2 逐层扩张行空间
取

#eqn([$ cal(A) = { a in { - 1 \, 0 \, 1 }^r : med sum_j a_j = 0 } \, #h(2em) N_(*) = sum_(h = 0)^(floor.l r \/ 2 floor.r) binom(r, 2 h) binom(2 h, h) . $], "",142)

显然 $N_(*) = \| cal(A) \|$。对于任意行 $i$、下标集 $I subset.eq { 1 \, dots.h \, r }$ 和符号指定 $sigma in { - 1 \, 1 }^I$，定义长度 $N_(*)$ 的行向量

#eqn([$ Z \( i \, I \, sigma \)_a = upright(bold(1))_(a \|_I = sigma) product_(j = 1)^r lambda_(i j)^(a_j) #h(2em) \( a in cal(A) \) . $], "",143)

令 $W_m$ 是 $\| I \| lt.eq m$ 的这些向量的复线性包，$W_(- 1) = 0$。最后 $W_r = bb(C)^(N_(*))$，因为可用 $upright(bold(1))_(a_j = 0) = 1 - upright(bold(1))_(a_j = 1) - upright(bold(1))_(a_j = - 1)$，把任一单坐标的选择写成这样的线性组合，再利用每个 $lambda_(i j)$ 非零。两轮的行点数下界均保证至少有一个行点。

若 $\| I \| = m gt.eq 1$ 且 $j in I$，保持 $I$ 中其余符号不变，则

#eqn([$ Z \( i \, I \, sigma_(j = + 1) \) equiv lambda_(i j)^2 Z \( i \, I \, sigma_(j = - 1) \) med \( mod med W_(m - 1) \) . $], "D1",144)

为证此式，用任意消去 $W_(m - 1)$ 的列向量 $c$ 右乘。只限制 $I \\ { j }$ 中符号的关系对每一行成立，故由前段可写成函数域恒等式 $X_j A + X_j^(- 1) B + C = 0$，其中 $A \, B \, C$ 分别来自 $a_j = 1 \, - 1 \, 0$，并且不含 $s_j$。对该恒等式仅改变 $s_j$ 符号再相减，得 $\( X_j - X_j^(- 1) \) \( A - B \) = 0$。形式元素 $s_j = X_j - X_j^(- 1)$ 非零，所以 $A = B$。现在才代入行点，得到所要的标量等式。有限维空间中一个子空间等于其双消去空间，故 (D1) 成立。特别要注意，这里没有在某个行点除以 $lambda_(i j) - lambda_(i j)^(- 1)$。

令 $d_m = dim W_m - dim W_(m - 1)$。定义

#eqn([$ L \( b \) = sum_(a = 0)^b binom(b, a) \( b - a + 1 \)^2 = 2^(b - 2) \( b + 1 \) \( b + 4 \) . $], "",145)

最后一个等式由二项式公式的前两次求导得到。由 (D1)，对每个大小为 $m$ 的 $I$，只需考虑全正号的向量即可扩张原空间。对固定 $I$，把每行除以非零的 $product_(j in I) lambda_(i j)$。余下的非零项是其余 $b = r - m$ 个变量的单项式在各行的值。展开每一项，含 $a$ 个指定平方根的项，其余系数在 $z \, w$ 中的两个单独次数都至多 $b - a$，故所有这些列都属于至多 $L \( b \)$ 个列向量的线性包。由行秩等于列秩，

#eqn([$ d_m lt.eq binom(r, m) L \( r - m \) \, #h(2em) sum_(m = 0)^r d_m = N_(*) . $], "",146)

有 $N_(*) gt.eq 3^r \/ \( 2 r + 1 \)$。确实，数字和的计数关于零对称，在非负半轴上不增。归纳时将序列 $c_j$ 换为 $c_(j - 1) + c_j + c_(j + 1)$，相邻差为 $c_(j - 1) - c_(j + 2) gt.eq 0$（$j gt.eq 0$），初始为空串。用 $L \( b \) lt.eq 2^b \( r + 4 \)^2$ 以及 $u = 24 \/ 25$，有

#eqn([$ frac(sum_(m lt.eq 0.325 r) d_m, N_(*)) lt.eq \( 2 r + 1 \) \( r + 4 \)^2 (frac(2 + u, 3))^r u^(- 0.325 r) < 0.001 . $], "",147)

第一步在二项式求和中每项乘以不小于一的 $u^(m - 0.325 r)$。末步用整数比较 $\( 74 \/ 75 \)^40 \( 25 \/ 24 \)^13 < 0.994$，以及 $0.994^12500 < 10^(- 30)$。于是

#eqn([$ M := sum_m m d_m > 0.324 r N_(*) . $], "D2",148)

=== 12.3 一个行列式中的全部独立选择
逐层扩张基，每层从 $\| I \| = m$ 的全正号向量中选 $d_m$ 个。得到一个 $N_(*)$ 阶方阵，每行带着固定的 $\( i \, I \)$，同一个 $i$ 可以多次出现。对每个这样的行位置，任选符号 $sigma in { - 1 \, 1 }^I$，将其行向量换成

#eqn([$ (product_(j in I) lambda_(i j)^(- sigma_j)) Z \( i \, I \, sigma \) . $], "",149)

由 (D1)，任意两种符号下的归一化行向量模 $W_(m - 1)$ 都相等。可以从初始符号出发一次只改一个符号证明这一点。每次改动都是加上早先各层张成空间中的向量，各层商空间的基均未变，所以行列式为同一个非零值 $Delta$。矩阵的元素都属于数域 $K$，复嵌入下得到的相等关系在 $K$ 中也成立。因此 $sum_v alpha_v log \| Delta \|_v = 0$。

对每个地方 $v$，在每个行位置独立取 $sigma_j$ 为 $U_(i \, v) - V_(j \, v)$ 的符号，零时任取。估计时把第 $a$ 列元素的模都乘以

#eqn([$ exp #scale(x: 180%, y: 180%)[\(] sum_j a_j V_(j \, v) #scale(x: 180%, y: 180%)[\)] . $], "",150)

因 $sum_(a in cal(A)) a_j = 0$，这些正实数的乘积为一。在无穷处可以实际乘列，在有限处仅在每个非零排列乘积的估计中插入这些因子。由于 $sum_j a_j = 0$，每个非零元素经此调整的模的对数为

#eqn([$ sum_(j in.not I) a_j log \| lambda_(i j) \|_v + sum_j a_j V_(j \, v) & = - sum_(j in I) sigma_j \( U_(i \, v) - V_(j \, v) \) + sum_(j in.not I) a_j epsilon.alt_(i j v)\
 & lt.eq - sum_(j in I) \| U_(i \, v) - V_(j \, v) \| + sum_(j in.not I) \| epsilon.alt_(i j v) \| . $], "",151)

在无穷处用 Hadamard 不等式，将每行的欧氏范数以上式对应的模上界乘 $sqrt(N_(*))$ 控制。在有限处用超度量不等式只需取最大的排列乘积。把所有地方的上界按 $alpha_v$ 加总，无穷处的权重和为一，故

#eqn([$ 2 M min_(i \, j) T_(i j) lt.eq 1 / 2 N_(*) log N_(*) + \( r N_(*) - M \) E_0 . $], "",152)

用 $N_(*) lt.eq 3^r$、$log 3 < 1.1$ 及 (D2)，因 $1.1 \/ \( 4 dot.op .324 \) < 0.85$、$\( 1 - 0.324 \) \/ \( 2 dot.op .324 \) < 1.05$ 得到 (D)。这与 (44) 对每一表项给出的严格下界矛盾。至此定理 2 得证。

== 13. 多项式分割和定理 1
此节回到原实平面。先设 $n gt.eq \( 2 K_0 \)^(3 L)$，令

#eqn([$ alpha = frac(1, 3 L - 2 B) \, #h(2em) k = floor.l n^alpha floor.r \, #h(2em) D = ⌊\( n \/ k^B \)^(1 \/ 3)⌋ \, #h(2em) s = n \/ D^2 . $], "",153)

这里的 $D$ 与前两节的次数界无关。有 $k gt.eq K_0$，$k gt.eq n^alpha \/ 2$，$k^B lt.eq n$，$D gt.eq \( n \/ k^B \)^(1 \/ 3) \/ 2 gt.eq 1 \/ 2$，所以整数 $D gt.eq 1$。又 $n gt.eq k^(3 L - 2 B)$，故

#eqn([$ s gt.eq n^(1 \/ 3) k^(2 B \/ 3) gt.eq k^L . $], "",154)

=== 13.1 有限点集的分割
取 $h = ceil.l log_2 D^2 ceil.r$。第 $i$ 轮，$i = 0 \, dots.h \, h - 1$，对之前所有多项式取严格正负号的至多 $2^i$ 个点集同时二分。用次数至多 $a_i = ceil.l sqrt(2 dot.op 2^i) ceil.r$ 的非零实多项式 $F_i$。这类多项式连同零构成维数 $\( a_i + 1 \) \( a_i + 2 \) \/ 2 > 2^i$ 的向量空间。取其中一个 $2^i + 1$ 维线性子空间，在单位系数球面上使用 Borsuk--Ulam 定理。对每个待二分集合 $V$ 取连续奇函数

#eqn([$ F mapsto sum_(p in V) tanh \( t F \( p \) \) $], "",155)

作一个分量，不足 $2^i$ 个则补零。对每个正整数 $t$ 得一公共零点。令 $t$ 趋于无穷，取收敛子列，其极限多项式仍在单位球面上。每个 $V$ 中严格正的点最多占一半，否则对应各项趋于一，其余各项至少为负一，与和为零矛盾。负点同理。取这个极限为 $F_i$。零点暂时留在分割面上，不参与以后的二分。

令 $F = product_i F_i$，$d = deg F$。空积为一，故 $D = 1$ 也适用。实多项式环无零因子，$F eq.not 0$。由几何级数，

#eqn([$ d lt.eq \( 1 + sqrt(2) \) sum_(i = 0)^(h - 1) 2^(i \/ 2) lt.eq frac(\( 1 + sqrt(2) \) sqrt(2), sqrt(2) - 1) D < 10 D . $], "",156)

所得严格符号类至多 $2^h lt.eq 2 D^2$ 个，每个类至多 $n \/ 2^h lt.eq s$ 个点。不要求一个符号类连通。

=== 13.2 计数
以原来 $n$ 个点为圆心各画单位圆，关联总数恰为 $2 U \( P_0 \)$。把某个圆与 $F = 0$ 相交的情形分开。

- 若整圆被 $F = 0$ 包含，则圆方程整除 $F$。可用 $z = x + upright(i) y \, w = x - upright(i) y$ 做可逆复线性换元。实圆提供无穷多个解，第 11.1 节的代入法说明相应的不可约二次式整除 $F$。不同圆给出互不相伴的因子，故至多有 $d \/ 2$ 个这样的圆，全部关联至多为 $5 D n$。
- 在其他圆上，把参数 $\( x \, y \)$ 写成圆心加 $\( cos t \, sin t \)$。非恒零的限制是次数至多 $d$ 的三角多项式，乘 $e^(upright(i) d t)$ 后是 $e^(upright(i) t)$ 的次数至多 $2 d$ 的非零多项式，最多有 $2 d$ 个不同零点。其余部分至多分成 $2 d + 1$ 个连通弧段，每段的各个符号均固定。包括无零点的整圆，此时只访问一个符号类。每个访问到的类若与该圆有少于 $k$ 个关联，称此访问为轻的。零点与轻访问合计每圆至多贡献 $2 d + \( 2 d + 1 \) k lt.eq 41 D k$ 个关联。
- 对每个严格符号类，把原有点补到恰有 $N = floor.l s floor.r$ 个互异点。因 $k^L$ 为整数，$N gt.eq k^L$。原来与本类有至少 $k$ 个关联的圆在补点后仍为富圆。对这批圆使用定理 2，原有富关联数在全部类内的总和至多为

#eqn([$ 2 D^2 s^2 \/ k^(B - 1) = frac(2 n^2, D^2 k^(B - 1)) lt.eq 8 n^(4 \/ 3) k^(1 - B \/ 3) . $], "",157)

由 $D lt.eq \( n \/ k^B \)^(1 \/ 3)$，总计

#eqn([$ 2 U \( P_0 \) lt.eq 54 thin n^(4 \/ 3) k^(1 - B \/ 3) lt.eq 108 thin n^(4 \/ 3 - frac(B - 3, 9 L - 6 B)) . $], "",158)

指数节省 $\( B - 3 \) \/ \( 9 L - 6 B \) > 10^(- 36)$，因为 $B - 3 = 0.02$ 而 $9 L dot.op 10^(- 36) = 0.018$。对 $1 lt.eq n < \( 2 K_0 \)^(3 L)$，用 $U \( P_0 \) lt.eq n^2$、$4 \/ 3 - c gt.eq 1$ 即得定理 1 的同一显式常数。这也涵盖 $n = 1$。证毕。

== 参考文献与核验范围
\[O\] OpenAI, #emph[A power saving for planar unit distances], 2026 年 9 月 23 日。

\[S\] József Solymosi, #emph[Rich unit circles and planar unit distances], arXiv:2612.46499v1，2026 年 12 月 29 日。比较基准为 Theorem 1.2 与 Corollary 1.3。

本稿中的第 1 至 13 节组成一条纸面论证。四次检验的多项式证书由第 7.5 节的有限整数算法核验，附带两种独立实现。其他部分的显式常数与第 8.3 节的 64 项整数检验也附复算脚本。另行提供的 Lean 4 工程对 \[S\] 的定量证明作了另一组修改，验证的是一个较小的指数节省。它没有形式化本稿的整条证明。

#pagebreak()
#set par(leading:.77em, spacing:1.02em)
== 附记　核验范围与剩余障碍
#v(2pt)
#text(font:sans,fill:accent,size:10pt)[归档日期 #h(.5em) 2026 年 12 月 30 日 #h(1fr) 本附记不参与正文证明]
#v(4pt)
=== A. 形式化的精确范围

令 $t=10^45$。Lean 工程证明对任意有限复平面点集，若 $2 lt.eq k lt.eq n^(1 \/ (6t^3))$，则所有至少经过 $k$ 个点的单位圆的圆心集合有限，其大小至多为 $4t^310 n^2 \/ k^(151 \/ 50)$。圆心可以在点集外。单位距离结论另以全称命题给出，常数 $A$ 的存在量词在点集的全称量词之前。#raw("P.sym2") 中的对角项因距离为零而被排除。

工具链为 Lean 4.37.1。定量入口有 57 项公理检查，定性入口有 1 项，均只报告 #raw("propext")、#raw("Classical.choice") 和 #raw("Quot.sound")。内核重放覆盖 #raw("modules.txt") 的 244 个本地模块、5809 个声明。两个入口文件另行检查。Mathlib 等外部依赖作为导入环境使用。此次沿用已有增量编译产物，档案提供从源码构建的说明。

=== B. 精确算术覆盖的部分

#raw("check36.py") 报告 114 项检查通过。第 7.5 节的六个多项式用 Bernstein 系数二分和整数插值分别验证。两套程序用不同公式求得相同的能量值
$ frac(323051315641,11812500000) < 27.4. $
代码只能证明输入它的有限断言。具体包括核实多项式在给定方域上的符号，不能据此推断从几何到这些多项式的推导无误。正文中的数域特化、条件分布、截断、代数表选取及分割仍属纸面论证。

=== C. 复审时最应注意的接口

- 第 4 至 6 节先区分端点相同的路径，再使用乘积公式。随机编码与随机分组的条件均值可能相关，应逐项检查式 (25)。
- 第 7 至 8 节需区分光滑密度的全尺度能量与离散分布的有限尺度能量，并保留半径相同、样本重复和截断端点的贡献。
- 第 10 至 12 节先由截断取得正质量，再检验式 (C2) 和平方根独立性。必须在函数域内消去非零形式因子后才代入特殊行。
- 第 13 节应分别计入整圆落在零集、圆仅有有限交点和严格符号类内的富关联。小类补点只会增加所选圆的关联数。

=== D. 与目标指数的差距

第 13 节给出的节省为 $(B-3) \/ (9L-6B)$。要靠这个表达式达到 $1 \/ 12$，在 $3L>2B$ 时须有 $L lt.eq 2B-4$。对 $B=3.02$，右端仅为 $2.04$。第 6 节分组及第 11 节选列所需的规模远大于此。这个障碍针对本文的估计，不能据此否定原命题。

=== E. 定量比较及核验入口

比较仅以正文所列文献 \[S\] 的 v1 推论 1.3 为准。若将上界指数写成 $4 \/ 3 - c$，则该版本的 $c$ 为 $1 \/ (3.375 dot.op 10^149)$。Lean 工程 v2 所证的 $c$ 与该数之比为 $1.25 dot.op 10^11$。这项比较只涉及指数中的节省量。两项上界的前置常数不同，不能据此比较特定 $n$ 的实际数值。

原形式化工程由 József Solymosi 发布，存档标识为 DOI #raw("10.5281/zenodo.25745050")。随附研究包内的 #raw("change.patch") 列出源代码修改。#raw("reports/final/full.log") 记录本次 Lean 核验，#raw("reports/final/arithmetic.log") 记录精确算术检查。复现步骤见 #raw("REPRODUCE.md")。

