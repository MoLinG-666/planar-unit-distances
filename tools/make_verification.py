"""Print the archived verification report as UTF-8 text. Does not execute Lean.
Usage from the root: python3 -I tools/make_verification.py > rebuilt-verification.txt
"""
from hashlib import sha256
from pathlib import Path
import sys

root=Path(__file__).resolve().parents[1]
reports=root/"reports/final"
project=root/"lean/UD-Lean-v2"
def get(name):
    return (reports/name).read_text(encoding="utf-8")
def ensure(test,msg):
    if not test:
        raise SystemExit(msg)
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

time=get("verify-times.txt")
full=get("full.log")
expected_replay="Replaying 5809 declarations in 244 local modules\nKernel replay succeeded."
ensure(time.rstrip().endswith("Exit status 0"),"Missing successful process exit.")
ensure(get("kernel-replay.txt").strip()==expected_replay and expected_replay in full,"Incomplete local replay.")
ensure(full.rstrip().endswith("Lean replay and axiom checks passed."),"Incomplete verification log.")
ensure("sorryAx" not in full and "error:" not in full,"Check Lean diagnostics.")
for stem,num in [("PlainCheck",1),("QuantCheck",57)]:
    ensure(f"{stem} passed {num} axiom checks." in full and get(stem+".txt") in full,stem)
for name in ["PlainCheck.txt","QuantCheck.txt","kernel-replay.txt","version.txt"]:
    ensure((project/"reports"/name).read_bytes()==(reports/name).read_bytes(),"Different outputs in "+name)
ensure("All offline source, report, and arithmetic checks passed." in get("offline-check.log"),"No offline verification.")
ensure("Supplementary axiom reports: 520 | distinct printed declaration names: 506" in get("extra-checks.log"),"Missing reader results.")
ensure("合计 114 项通过" in get("arithmetic.log") and "All certificates passed." in get("arithmetic.log"),"No arithmetic verification.")
ensure("Typst warnings: 0" in get("typeset.log") and digest(root/"manuscript/UD-Final.pdf") in get("typeset.log"),"PDF checksum mismatch.")
ensure("Local work tree matches all 256 Lean sources" in get("source-check.txt"),"Staging tree not compared.")
meta="""Erdős 平面单位距离问题　｜　归档核验记录
2026 年 12 月 30 日 · 正文 UD-36 · 形式化工程 UD-Lean-v2

本次未证明 U(P) ≤ C n^(5/4)，也未给出反例。
Lean 4 对无序点对证明了存在统一 A > 0，使
    U(P) ≤ A n^(4/3 - 1/(2.7 × 10^138))。
纸面候选的指数为 4/3 - 10^(-36)。这条更强的论证没有经过全文形式化。
四指数草稿与浮点试验未被用作证明。

核验范围
  · 预先编译的 Mathlib 等外部依赖，增量编译的本地 Lean 模块。
  · 最终运行使用 bash utilities/verify.sh final。该环境的脚本原件见 archive/utilities/。
  · 57 条定量、1 条定性入口公理报告。244 个本地模块，5809 个声明重放成功。
  · 八份辅助检查与一次环境诊断另行运行。520 条公理输出涉及 506 个不同的声明名。
    批次之间有重叠，不能相加。所列公理未超出 propext、Classical.choice 和 Quot.sound。
  · 114 项有限算术检查。两种算法分别验证六个多项式，并分别求得同一精确能量。
    这些运算不能代替检查将几何命题归约到所输入算式的纸面推理。
  · 前两次收尾重放都在内核给出结果前以状态 143 中断，未视为成功。下列主日志来自完整重试。
    早先已完成的 v2 核验以及这次重试的两个入口、版本与重放输出逐字节一致。
  · 附带的离线核对程序只重算算术及比对文件与已有日志。独立执行 Lean 请见 REPRODUCE.md。
"""
chunks=[meta.rstrip()]
files=[
 ("核验进程时间及状态","verify-times.txt"),
 ("Lean 版本","version.txt"),
 ("最终重试的完整 Lean 输出","full.log"),
 ("辅助文件检查汇总","extra-checks.log"),
 ("原始工程差异与当前工作树核对","source-check.txt"),
 ("本地模块及导入关系","module-index.log"),
 ("三份精确算术程序输出","arithmetic.log"),
 ("排版检查","typeset.log"),
 ("从分章源重建正文","body-reproduction.log"),
 ("复现正文和整合 PDF 的版面、文字、书签及渲染","pdf-reproduction.log"),
 ("既有四个压缩包的内容比对","snapshot-check.txt"),
 ("存档前工作目录核对","working-files.txt"),
 ("离线检查输出 · 生成根清单之前","offline-check.log"),
]
for title,name in files:
    chunks.append("===== "+title+" · reports/final/"+name+" =====\n"+get(name).rstrip())
for attempt in ["partial-replay","partial-replay-2"]:
    status_path=root/"archive/build"/attempt/"STATUS.txt"
    chunks.append("===== 中断记录 · "+status_path.relative_to(root).as_posix()+" =====\n"+status_path.read_text(encoding="utf-8").rstrip())
paths=[root/"manuscript/UD-Final.pdf",root/"manuscript/UD-Final.typ",root/"proof36/UD-36.md",project/"SHA256SUMS",project/"QuantCheck.lean",project/"QuantComplete.lean",project/"change.patch"]+[reports/name for _,name in files]
chunks.append("===== 主要文件 SHA-256 =====\n"+"\n".join(digest(p)+"  "+p.relative_to(root).as_posix() for p in paths))
sys.stdout.buffer.write(("\n\n".join(chunks)+"\n").encode("utf-8"))
