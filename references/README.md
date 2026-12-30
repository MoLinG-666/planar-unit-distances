# 文献、原始工程与署名

## 正文使用的两项来源

* **[O]** OpenAI, *A power saving for planar unit distances*, 2026 年 9 月 23 日。原稿提出数域方法。正文第 1 节列出借用的方法。核对过的 PDF 的 SHA-256 为 `72bfa9153772b2124385cf4e53a5557320ab92e29fe4bdcb35a05a34481aede0`。
* **[S]** József Solymosi, *Rich unit circles and planar unit distances*, [arXiv:2612.46499v1](https://arxiv.org/abs/2612.46499v1)，2026 年 12 月 29 日。比较对象是该版定理 1.2、推论 1.3 和附录 A。该版推论的指数节省量为 \(1/(3.375\cdot10^{149})\)。核对过的 PDF 的 SHA-256 为 `abc2f10189d4edf0c8fdb3c65033a6a8e46ead2a423fa2fa4d74ed5d59f536e1`。

另曾查阅 *A subquadratic bound for three-rich unit circles*，署名 Erdős 104 research project，2026 年 12 月 12 日的独立核验草稿。主结果不以该草稿为前提。其 PDF 的 SHA-256 为 `693ec3a726be69579efdc309363bcc51899ec86ec9e286cb357ee6f0a74ecac0`。

本包给出以上文献信息与所核对 PDF 的摘要值，未附第三方论文全文。比较限于指定版本，不主张覆盖全部文献或确认首创性。

## 原始 Lean 代码和修改

`rich.zip` 是 József Solymosi 的 *Rich unit circles and planar unit distances — Lean formalization* 原始存档，[DOI 10.5281/zenodo.25745050](https://doi.org/10.5281/zenodo.25745050)。其 README 自称 proof sources version 12。原始文件 SHA-256 为

`d81db8733bfd68789effa55f7df01d6cc32437ba8352aeb92b0f803d4aa19def`。

原存档按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 标示，具体代码中另有许可的部分保留各自许可。包内的 `lean/UD-Lean-v2` 和 `archive/UD-Lean-v1` 分别是本次工作的两个定量改写版本。保留原作者、贡献者、文件头、原说明和相应许可。原作者未为这些修改背书。`README-original.md` 中的参数和核验说明针对原版。v2 的实际修改见 `change.patch` 和当前 `README.md`。

* `QuantPartition` 系列中有五个文件改编自 OpenAI 的形式化工作。来源和改编说明见相应文件头及 `QuantPartition-LICENSE.txt`。
* `BatchReplay.lean` 改编自 Lean 4 的 LeanChecker，作者为 Kim Morrison、Sebastian Ullrich，参见 `BatchReplay-LICENSE.txt`。
* Lean、Mathlib 等由各自的发行渠道提供，版本锁定信息位于 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json`。

原始压缩包仅用于比对、保留许可和审查修改，无须先解压或先打补丁才能验证 v2。
