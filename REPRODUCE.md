# 从存档复现

以下命令以 Linux、Bash 和 UTF-8 环境为例。从解压出的 `UD-Final/` 根目录开始，除非另行注明。核验分为文件完整性、有限算术、Lean 证明和 PDF 排版四部分。每部分都能单独运行。

## 1. 原包与离线检查

在 ZIP 所在目录可先核对随附的外部摘要。把解压目录放在空位置，避免覆盖已有工作。

~~~bash
sha256sum -c UD-Final.zip.sha256
unzip UD-Final.zip
cd UD-Final
sha256sum -c SHA256SUMS
python3 -I tools/check_bundle.py
~~~

最后一条命令只依赖 Python 3.10 或更高版本的标准库。不要使用 `-O` 或 `-OO`。它读取总清单和各版本子清单，检查原版与 v2 的源码差异、指数的有理数等式、正文拼接、已保存的公理和重放日志，并重新运行当前三份精确算术脚本。若没有 `sha256sum`，它也会验证包内 SHA-256。此步骤检查现有的 Lean 日志，真正重新执行 Lean 需按第 3 节操作。

SHA-256 用于检测文件内容变化，不是作者身份签名。根清单覆盖各个目录内交付的文件，不递归包含自身。生成的本地构建目录或复现输出不列入原清单。

## 2. 单独运行精确算术

~~~bash
(
  set -e
  cd proof36
  python3 -I -X utf8 check36.py
  python3 -I -X utf8 cert4.py
  python3 -I -X utf8 cert4ind.py
)
~~~

三项输出依次对应 `reports/final/check36.log`、`cert4.log` 和 `cert4ind.log`，合并记录为 `reports/final/arithmetic.log`。本次使用 Python 3.12.3。预期结果如下。

* 114 项分组算术检查通过，包括正文第 8.3 节的有限整数比较。
* 六个多项式的 Bernstein 二分证书通过。按脚本输出顺序，叶节点数为 9、8、11、7、1、5。脚本的符号参数 \(s\) 对应 \(6.8-F-sR\)。
* 整数插值算法在 \(8\times8\) 个子方块上检查每个多项式的 \(23232\) 个变换后系数，六组均严格为正。两种能量计算都得到 \(323051315641/11812500000\)。

第 7.5 节说明从系数到方域上符号的推理。两份程序采用不同的代数表示和核算算法，仍可能共同受到正文公式转录错误影响。这里没有形式化整条分析和几何论证。

## 3. 重新执行 Lean 4

### 标准方式

需要 Git、Elan、Bash、可用网络及数 GB 以上可用空间。Elan 将按照 `lean-toolchain` 选择 Lean 4.37.1。请保留 `lake-manifest.json`，其中 Mathlib v4.37.1 的锁定提交为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。

~~~bash
(
  set -eo pipefail
  cd lean/UD-Lean-v2
  sha256sum -c SHA256SUMS
  bash check.sh 2>&1 | tee ../../lean-rerun.log
)
~~~

首次构建会下载依赖和缓存，检查本地证明模块和两个入口文件，再调用 `BatchReplay.lean`。若依赖与缓存已齐备，可将 `bash check.sh` 替换为 `bash check.sh --cached`。日志写入工程的 `.lake/verification/` 及上面的 `lean-rerun.log`。原版 ZIP、补丁和 v1 都不需要参与此构建。`check.sh` 的成功结束语与本地复跑脚本略有不同，关键行应包括

~~~text
PlainCheck passed 1 axiom checks.
QuantCheck passed 57 axiom checks.
Replaying 5809 declarations in 244 local modules
Kernel replay succeeded.
~~~

已成功构建时，以下命令可单独复查入口与内核重放。

~~~bash
(
  set -e
  cd lean/UD-Lean-v2
  lake env lean -j 2 -DwarningAsError=true QuantCheck.lean
  lake env lean -j 2 -DwarningAsError=true PlainCheck.lean
  lake env lean -j 2 --run BatchReplay.lean $(cat modules.txt)
)
~~~

读者可另行检查上游的八份辅助文件和一份环境诊断。下列命令在总目录运行，前提是 v2 工程已成功构建。

~~~bash
python3 -I tools/extra_lean_checks.py --out extra-recheck
~~~

辅助检查与定理入口可能重复打印相同声明，不能把输出条数相加当作独立声明总数。

### 本次验证实际采用的方式

本次使用 Lean 4.37.1，提交 `6be762c4573d467cf3159beda61a8e74cc269a36`，平台 `x86_64-unknown-linux-gnu`。之前已按依赖顺序编译本地模块，使用预置 Mathlib 编译缓存。对变动模块和受影响的依赖者作增量编译。最终复跑沿用这些编译产物，没有在空环境重新下载和构建 Mathlib。

在已配置 `LEAN_PATH` 的工作目录，编译单个模块使用 `lean -j 2 -DwarningAsError=true -o 模块.olean 模块.lean`。最终以如下命令检查入口并重放。

~~~bash
lean -j 2 -DwarningAsError=true QuantCheck.lean
lean -j 2 -DwarningAsError=true PlainCheck.lean
lean -j 2 --run BatchReplay.lean $(cat modules.txt)
~~~

对应的原环境脚本为 `archive/utilities/build.py`、`leanenv`、`verify.sh`。最后一次的入口脚本为同目录下的 `verify-once.sh`，用于保存整套运行的输出和退出码。它们有固定路径。使用本包复现时请优先选择标准方式。最终核验日志位于 `reports/final/`，较早的 v2 编译和验证记录位于 `lean/UD-Lean-v2/reports/`。后者内的 `build.txt` 只列重编译模块，最后一行统计全部 244 个模块。

`tools/check_sources.py` 能读取 `references/rich.zip`、重建整份差异并核对 `change.patch`。本次还以 `--work` 传入包含编译产物的原工作树，逐字节核对 256 个 Lean 源文件和 6 个配置或检查文件，并检查 244 个编译文件与源码及本地导入的时间顺序。时间戳只能辅助排查旧缓存。若要从源代码重新建立对应关系，请在空目录运行上述标准构建。

内核重放从外部导入环境出发，在每个本地模块均未预先导入的条件下重放本地声明。Mathlib 等外部模块在此次重放范围之外。入口文件中的定理由 Lean 另行检查。信任边界包括 Lean 内核及依赖环境。入口的公理输出为 `propext`、`Classical.choice`、`Quot.sound`。

## 4. 重建论文

可直接阅读 `manuscript/UD-Final.pdf`。若只需从完整排版源生成 PDF，安装 Typst 0.15.2 及字体后，在总目录执行

~~~bash
mkdir -p rebuilt
typst compile manuscript/UD-Final.typ rebuilt/UD-Final.pdf
~~~

本次实际采用 Python 的 Typst 绑定。推荐在独立虚拟环境中安装 `typst==0.15.2` 和 `PyMuPDF==1.25.5`。字体清单见 `utilities/style.typ`。环境使用 Noto Serif CJK SC、Noto Sans CJK SC、Liberation Sans 和 DejaVu Sans Mono，Typst 提供 Libertinus Serif 和 New Computer Modern Math。若字体或排版器变动，可能改变页数、分页和 PDF 哈希值。

~~~bash
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install typst==0.15.2 PyMuPDF==1.25.5
python3 tools/make_manuscript.py rebuilt
cmp manuscript/UD-Final.typ rebuilt/UD-Final.typ
~~~

此程序在第 1 页加入核验状态与导读，在最后一页加入核验附记，中间直接使用 `proof36/UD-36.typ` 的正文。它核对内页文本、误留标号及页边距，输出见 `reports/final/typeset.log`。在基准环境中应为 22 页、正文 158 个独立公式块。PDF 元数据可能导致字节差异。

若还需从全部分章 Markdown 重新生成正文，请另备 Pandoc 3.9，并确保 `pandoc` 在 PATH 中。也可使用提供这一版本的 `pypandoc_binary==1.17`，把其 `pypandoc/files` 子目录加入 PATH。

~~~bash
pandoc --version
mkdir -p rebuilt/body
DOCNAME=UD-36 python3 utilities/typeset.py baseNext rebuilt/body
cmp proof36/UD-36.md rebuilt/body/UD-36.md
cmp proof36/UD-36.typ rebuilt/body/UD-36.typ
~~~

分章源按 `01.md` 至 `11.md` 排列，共 13 节。`reports/final/body-reproduction.log` 记录了本次从分章源复现后对文字和渲染结果的比对。`archive/baseT` 是未整合草稿，不是此过程的输入。

环境和字体齐备时，也可在总目录执行 `python3 tools/check_typeset.py`。该脚本在临时目录中完成上述两个重建过程，逐字节比较 Markdown 和 Typst 源，并逐页比较 20 页正文与 22 页论文各自的页面尺寸、文字、书签和 72 dpi RGB 渲染图。输出见 `reports/final/pdf-reproduction.log`。这是针对本次版本的严格复现测试。字体、渲染库或平台差异可能导致像素不同。

## 5. 单独比对记录与源码索引

下列检查只读已保存的源码和记录。第一条命令验证本地模块索引。第二条和第三条从分项日志重新汇总核验文本并与保存版本比较。汇总文本包含最终 Lean 运行的起止时间和退出状态，也标明与原来检查中断的区别。

~~~bash
python3 -I tools/module_index.py
python3 -I tools/make_verification.py > rebuilt-verification.txt
cmp reports/final/UD-Verification.txt rebuilt-verification.txt
~~~

`reports/final/module-index.tsv` 每行对应一个重放模块，记录源文件、SHA-256、与原始存档比较是否有改动、两个入口能否通过导入关系到达该模块，以及模块直接导入的文件。索引适用于这批源码的单行导入语法。它不分析证明项的依赖，也不能代替 Lean 检查。`reports/final/module-index.log` 给出统计。前两次收尾中断的输出单列于 `archive/build/partial-replay/` 和 `archive/build/partial-replay-2/`，不参与结果汇总中的成功判定。

如果另有四个早期 ZIP，可用 `python3 -I tools/compare_snapshots.py 目录名` 比对 `UD-Lean-v1.zip`、`UD-Lean-v2.zip`、`UD-36.zip`、`UD-52.zip` 的成员路径、CRC 和内容。本次结果在 `reports/final/snapshot-check.txt`。总包直接包含四套文件，复现不需要这些外部 ZIP。

## 6. 旧版本和总包

`archive/` 只用于追溯，请先读该目录的说明，避免对现有文件运行一次性改稿或清理脚本。旧 v1 工程可在它自己的目录运行 `bash check.sh`。旧纸面稿可在 `archive/proof52` 运行 `python3 -I check52.py`。两者都不参与当前证明的核验。

如需从未改动的解压副本重新封装，执行 `python3 -I tools/repack.py ../UD-copy.zip`。此程序只读取总清单列出的文件和清单自身，会核验所有文件内容，忽略新生成的缓存和构建目录，并生成外部摘要。不同压缩库生成的 ZIP 字节可能有差异，可对照包内清单核验内容。
