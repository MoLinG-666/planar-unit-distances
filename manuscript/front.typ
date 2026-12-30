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

