# 单位距离问题的显式指数改进 · Lean 4 复核包 v1

这是对 József Solymosi 的 *Rich unit circles and planar unit distances — Lean formalization* 第 12 版的参数修改。原代码和证明归原作者及各文件所列贡献者。本包沿用 [Zenodo 原版](https://doi.org/10.5281/zenodo.25745050) 的 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可及包内各自适用的许可。保留了两个许可文件及各模块署名。原作者未为本修改背书。README-original.md 是原版说明，其中的数值和重放记录指原版。当前版本的修改、重放报告见 change.patch、reports 及下文。

## 定理

直接阅读 QuantCheck.lean 的 unit_distances。对任意有限复平面点集 P 存在统一的正常数 A，单位距离无序对数至多为

$$A|P|^{4/3-1/(1.728\cdot10^{149})}.$$

复平面取通常欧氏距离。P.sym2 允许重对，但距离一排除了它们。定理把存在量 A 放在 P 的全称量词之前。该结果未达到 5/4，也没有验证另外的手稿中更强的论证。

变动仅涉及七个 Lean 文件。将参数 t 从 $5\cdot10^{48}$ 降到 $4\cdot10^{48}$，同时把 QuantNumBudget 中的两个辅助界分别换成 $1.55\cdot10^{-24}$ 及 $6.3\cdot10^{16}$，同步更新整数取样规模和结论中的精确分母。原来论证中的节省是 $1/(2700t^3)$。本变化把节省乘以 $125/64$。全部差异由 change.patch 给出。

## 复核

建议在空目录解包，进入本目录，使用原始锁定的 Lean 和 Mathlib 4.37.1。安装 Git 和 Elan 后运行

~~~sh
sha256sum -c SHA256SUMS
bash check.sh
~~~

前一命令只用于文件完整性。后一命令使用保留的原版构建脚本，下载缓存并按锁定清单构建，检查定理和依赖的公理，然后使用 BatchReplay.lean 重放本项目的全部 244 个模块。若本地已有所需的缓存，可用 bash check.sh --cached。需为外部依赖留出数 GB 空间。复核过程中脚本将生成新报告到 .lake/verification。所有证明均可从本包的源码开始检查。

此处实际使用相同工具链与预置的 Mathlib 编译缓存，按模块依赖次序分别用 lean -j 2 -DwarningAsError=true -o 模块.olean 模块.lean 编译，接着以 lean -j 2 -DwarningAsError=true 分别检查 PlainCheck.lean 和 QuantCheck.lean，再执行

~~~sh
lean -j 2 --run BatchReplay.lean $(cat modules.txt)
~~~

本地重放得到 244 个模块、5808 个声明，57 个定量和 1 个定性公理检查只报告 propext、Classical.choice、Quot.sound。详情见 reports/verify.log。重放只重放项目模块，导入的 Mathlib 作为依赖使用。重放声明数与原发布包的旧报告不同，读者可比较源码、模块列表以及定理陈述。


原发布包 rich.zip 的 SHA-256 为 d81db8733bfd68789effa55f7df01d6cc32437ba8352aeb92b0f803d4aa19def。
