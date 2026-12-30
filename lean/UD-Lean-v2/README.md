# 单位距离问题的显式指数改进 · Lean 4 复核包 v2

这是对 József Solymosi 的 *Rich unit circles and planar unit distances — Lean formalization* 第 12 版的定量证明修改。原代码和证明归原作者及各文件所列贡献者。本包沿用 [Zenodo 原版](https://doi.org/10.5281/zenodo.25745050) 的 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可及包内各自适用的许可。保留了两个许可文件及各模块署名。原作者未为本修改背书。README-original.md 是原版说明，其中的数值和重放记录指原版。当前版本的修改、重放报告见 change.patch、reports 及下文。

## 定理

直接阅读 QuantCheck.lean 的 unit_distances。对任意有限复平面点集 P 存在统一的正常数 A，单位距离无序对数至多为

$$A|P|^{4/3-1/(2.7\cdot10^{138})}.$$

复平面取通常欧氏距离。P.sym2 允许重对，但距离一排除了它们。定理把存在量 A 放在 P 的全称量词之前。该结果未达到 5/4，也没有验证另外的手稿中更强的论证。

此次修改涉及 23 个 Lean 文件。与原版比较，将参数 $t$ 从 $5\cdot10^{48}$ 降至 $10^{45}$，取 $\tau=3\cdot10^{-13}$，富圆指数保持为 $151/50$。富圆定理的范围为 $2\le k\le |P|^{1/(6t^3)}$，其系数现为 $4t^{310}$。小 $k$ 的界由此有所放宽，定量论证从 $k\ge t^{300}$ 开始。单位距离指数的节省为 $1/(2700t^3)$，等于原版节省的 $125000000000$ 倍。所有幂均按精确值处理。

主要修改包括重算 QuantNumBudget 中抽样和交叉项的误差，调整 QuantNumDisk 和 QuantDiscSelect 的圆盘估计及选取阈值，在 QuantRotation 中给高度偏低的路径单独计费。该处用到的非负量为
$$
120e+|h-S_R/2|+(S_R/2-h)=120e+2\max(0,S_R/2-h).
$$
这使得所有误差不超过 $.0027 S$、高度至少 $S/4$ 的路径合计概率仍至少为 $.2$。取 $S>50000$，行列式估计给出的 $38+90\cdot.0027 S<S/4$ 仍能导出矛盾。其余接口、取样规模和最终定理作了同步修改。全部差异由 change.patch 给出。

## 复核

建议在空目录解包，进入本目录，使用原始锁定的 Lean 和 Mathlib 4.37.1。安装 Git 和 Elan 后运行

~~~sh
sha256sum -c SHA256SUMS
bash check.sh
~~~

前一命令只用于文件完整性。后一命令使用保留的原版构建脚本，下载缓存并按锁定清单构建，检查定理和依赖的公理，然后使用 BatchReplay.lean 重放本项目的全部 244 个模块。若本地已有所需的缓存，可用 bash check.sh --cached。需为外部依赖留出数 GB 空间。复核过程中脚本将生成新报告到 .lake/verification。所有证明均可从本包的源码开始检查。

此处实际使用相同工具链与预置的 Mathlib 编译缓存，按模块依赖次序进行增量编译，复用未修改且依赖未变的模块。其余模块用 lean -j 2 -DwarningAsError=true -o 模块.olean 模块.lean 编译，接着以 lean -j 2 -DwarningAsError=true 分别检查 PlainCheck.lean 和 QuantCheck.lean，再执行

~~~sh
lean -j 2 --run BatchReplay.lean $(cat modules.txt)
~~~

本地重放得到 244 个模块、5809 个声明，57 个定量和 1 个定性公理检查只报告 propext、Classical.choice、Quot.sound。详情见 reports/verify.log。重放只重放项目模块，导入的 Mathlib 作为依赖使用。重放声明数与原发布包的旧报告不同，读者可比较源码、模块列表以及定理陈述。


原发布包 rich.zip 的 SHA-256 为 d81db8733bfd68789effa55f7df01d6cc32437ba8352aeb92b0f803d4aa19def。
