# Erdős 平面单位距离问题 · 研究归档

2026 年 12 月 30 日　｜　[22 页中文论文](manuscript/UD-Final.pdf)　｜　[复现说明](REPRODUCE.md)　｜　[核验记录](reports/final/UD-Verification.txt)　｜　[障碍与后续方向](OBSTACLES.md)

**原命题仍未由本次工作解决。** 对任意由 $n\ge 1$ 个互异点组成的平面点集 $P$，令 $U(P)$ 表示距离恰为一的无序点对数。本次没有证明存在统一的 $C>0$ 使 $U(P)\le C n^{5/4}$，也没有给出使 $U(P)/n^{5/4}$ 无界的反例族。以下上界都不要求一般位置。

## 三种证据的区别

**一、Lean 4 已形式化的定理。** 工程 v2 的结论为

$$
\exists A>0\quad \forall P\subset \mathbb R^2\ \text{有限},\qquad
U(P)\le A|P|^{\,4/3-1/(2.7\cdot 10^{138})}.
$$

具体陈述见 [QuantCheck.lean](lean/UD-Lean-v2/QuantCheck.lean) 的 `unit_distances`，证明调用 [QuantComplete.lean](lean/UD-Lean-v2/QuantComplete.lean) 的 `unit_distance_explicit`。复平面取通常欧氏距离，`P.sym2` 将交换两点的顺序视为同一对。重对距离为零，被筛选条件排除。常数 $A$ 的存在量词在点集全称量词之前。不要把下述纸面候选的常数代入该 Lean 定理。

工程修改自 József Solymosi 的原始形式化项目第 12 版。主要变化是取 $t=10^{45}$ 并重算选取、误差和旋转步骤。在 $2\le k\le |P|^{1/(6t^3)}$ 时，`rich_unit_circles` 给出全部 $k$ 富单位圆的数量上界 $4t^{310}|P|^2/k^{151/50}$，圆心可在点集外。见 [v2 修改说明](lean/UD-Lean-v2/README.md)、[代码差异](lean/UD-Lean-v2/change.patch) 及 [来源和许可](references/README.md)。

最终复跑于 2026 年 12 月 30 日 19:26:29 至 19:40:38 UTC 完成，退出码为 0。Lean 4.37.1 成功重放 244 个本地模块中的 5809 个声明。两个主入口的 57 项定量和 1 项定性公理检查均只报告 `propext`、`Classical.choice`、`Quot.sound`。八份辅助文件另有 520 条公理报告，涉及 506 个不同的声明名，另检查了一份环境诊断文件。检查中有重复声明，不与重放数相加。

若记单位距离指数为 $4/3-c$，相对于论文 [S] 即 arXiv:2612.46499v1 的推论 1.3，v2 的节省量 $c$ 从 $1/(3.375\cdot10^{149})$ 增至 $1/(2.7\cdot10^{138})$，比值为 $125000000000$。这个比值只比较指定版本的指数节省。它无法直接比较固定 $n$ 时的上界数值。本包不主张已穷尽其他文献或确立优先权。

**二、正文的纸面候选证明。** 归档论文第 2 至 21 页保留 UD-36 的完整 13 节正文。第 1 页说明核验状态，第 22 页列出核验范围。正文提出

$$
K_0=10^{20000000},\quad L=2\cdot10^{33},\qquad
U(P)\le (2K_0)^{3L}n^{\,4/3-10^{-36}}.
$$

第 2 至 12 节处理富圆的关联总数，第 13 节用多项式分割转为单位距离上界。该稿给出了论证和显式常数，仍待独立审查，未经过同行评议，也未由上述工程全文形式化。正文中的“定理”“证毕”指纸面稿的论述层级。114 项整数或有理数检查和两份多项式证书只支持各自覆盖的断言。它们没有核验几何、概率、分析和代数部分的全部推理。

**三、未验证的设想与草稿。** 四指数行列式分支缺少对未经截断势差的必要控制，也未按新列数核实式 (C2)。它被单独放在 `archive/`，没有用于前述两项结论。旧笔记中的数值实验和猜测也不作为证明。

## 为什么没有得到题设指数

从 $4/3$ 到 $5/4$ 要节省 $1/12$。两项节省都小于 $1/12$。即使接受纸面候选，其第 13 节使用的表达式 $(B-3)/(9L-6B)$ 要达到 $1/12$ 也要求 $L\le 2B-4$，这里假定 $3L>2B$。当 $B=3.02$ 时右端为 $2.04$，而稿中取 $L=2\cdot10^{33}$。分组和选列的规模条件、退化情形的复审位置以及未解决的接口见 [OBSTACLES.md](OBSTACLES.md)。

## 从哪里开始核验

1. 阅读 [论文](manuscript/UD-Final.pdf) 和 [含 LaTeX 公式的正文](proof36/UD-36.md)。[分节审查指引](proof36/README.md) 列出了待逐步确认的推导。
2. 查阅 [Lean 入口与重放原始日志](reports/final/full.log)、[公理检查明细](reports/final/QuantCheck.txt)、[辅助检查](reports/final/extra-checks.log)、[模块索引](reports/final/module-index.tsv) 和 [算术输出](reports/final/arithmetic.log)。归档环境采用 Lean 4.37.1、锁定的 Mathlib 编译缓存和已经增量编译的本地模块。内核重放覆盖本项目模块，Mathlib 等外部库作为依赖导入。前两次收尾重放以状态 143 中断，分别保留[第一次](archive/build/partial-replay/STATUS.txt)和[第二次](archive/build/partial-replay-2/STATUS.txt)的记录，均不计为成功。
3. 解压后在总目录运行 `python3 -I tools/check_bundle.py`，核对清单、原始工程差异、已存日志、论文组装和精确算术。该命令不会启动 Lean。按 [REPRODUCE.md](REPRODUCE.md) 运行 `lean/UD-Lean-v2/check.sh` 可从源代码重建并重放。外部库和工具链须另外提供。

## 文件索引

| 位置 | 内容 |
|---|---|
| `manuscript/` | 完整 PDF、整合后的 Typst 源文件、首页和附记 |
| `proof36/`、`baseNext/` | 保留原稿、11 份分章源、三份精确核算脚本与输出 |
| `lean/UD-Lean-v2/` | 工程源码、锁定文件、补丁、模块表、构建脚本、首轮成功记录 |
| `reports/final/` | 收尾复跑、辅助入口、来源差异、排版和离线核验记录 |
| `tools/`、`utilities/` | 交付检查、论文组装、排版与复算、封包程序 |
| `references/` | 原始 Lean 工程压缩包、文献标识、来源与许可 |
| `archive/` | 历史 v1、UD-52、未整合分支、旧代码、实验与构建记录。请先阅读该目录的说明，勿批量运行历史脚本。 |
| `SHA256SUMS` | 包内除清单自身之外的交付文件摘要 |

复现不需要运行历史改稿程序，也不需要依赖数值优化的浮点输出。
