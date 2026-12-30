# Rich unit circles and planar unit distances

Lean 4 formalization accompanying the paper by **József Solymosi**, University of British Columbia and Óbuda University. This archive contains version 12 of the proof sources.

## Start here

You can inspect the three theorem statements without installing Lean. Open [PlainCheck.lean](PlainCheck.lean) and the first two theorems of [QuantCheck.lean](QuantCheck.lean) in a text editor. They use finite sets of complex numbers, the usual distance and cardinality. The two files apply the project theorems directly.

| Paper | Statement in the reader files | Main proof |
| --- | --- | --- |
| Theorem 1.1 | `k_rich_unit_circles` | [EndAll.lean](EndAll.lean) · `RichCircles.allRichCentres` |
| Theorem 1.2 | `rich_unit_circles` | [QuantComplete.lean](QuantComplete.lean) · `RichCircles.Quant.quantitative_all_centres` |
| Corollary 1.3 | `unit_distances` | [QuantComplete.lean](QuantComplete.lean) · `RichCircles.Quant.unit_distance_explicit` |

The first statement counts **all** centres of unit circles through at least $k$ of the $N$ points, including centres outside the set. It gives a bound $C_b N^2/k^b$ for every $b>2$ in a range $2\le k\le N^{\delta_b}$.

The second statement takes $t=5\cdot10^{48}$ and $\delta=1/(6t^3)$. It bounds the same count by $4t^{210} N^2/k^{151/50}$ for $2\le k\le N^\delta$.

The third statement counts unordered pairs at distance one, with exponent $4/3-1/(3.375\cdot10^{149})$. The leading constant is existential. The expression `P.sym2` denotes unordered pairs with repetition. The distance condition excludes the diagonal.

## Reproduce the checks

1. Install Git and [Lean via Elan](https://lean-lang.org/install/). Use a terminal with Bash, for example Terminal on macOS or a Linux shell.
2. Extract the entire ZIP. In the terminal, change to the folder containing this README, `lean-toolchain` and `lakefile.toml`. On a Mac you can type `cd `, drag the extracted folder into Terminal and press Return.
3. Run the following command.

```bash
bash check.sh
```

The first run needs an internet connection, several gigabytes of free space and time to download and build dependencies. Keep `lake-manifest.json` unchanged. The project pins Lean 4.37.1 and Mathlib v4.37.1. When the dependencies and their caches are already present, use `bash check.sh --cached`.

The script builds the proof modules, checks both reader files and runs a separate kernel replay of the project declarations. Expect the following final lines.

```text
Replaying 5809 declarations in 244 local modules
Kernel replay succeeded.
All three statements checked. Kernel replay passed.
```

The checks report the three standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. See [the qualitative statement](reports/PlainCheck.txt), [the numerical statements and checks](reports/QuantCheck.txt) and [the replay result](reports/kernel-replay.txt) for the outputs included with this release. A new run writes its own reports under `.lake/verification`.

After the build, the two short checks can also be run separately.

```bash
lake env lean PlainCheck.lean
lake env lean QuantCheck.lean
```

## Where to find an argument

| Paper | Selected entry points |
| --- | --- |
| §2. Choice of the graph | [Maximization](ActualMax.lean), [density](ActualDensity.lean), [agreement](ActualAgree.lean) |
| §§3–4. Specialization, places and grids | [Number field](ActualField.lean), [weights](PlaceWeights.lean), [displacement](SquareShift.lean), [switch of coordinate](RichCircles/GridSwitch.lean) |
| §5. Endpoint concentration and rotations | [Concentration](EndConcentration.lean), [rectangle quotients](EndRectangle.lean) |
| §6. The same six columns for every row | [Escaping a curve](EndCurve.lean), [selection](EndChoose.lean), [dimension](EndSpace.lean) |
| §7. Six anchors | [Independent square roots](EndIndependentRoots.lean), [algebraic obstruction](EndProposition.lean), [table](EndTable.lean) |
| §§8–9. Resampling and the four-edge walk | [Minority bound](ActualMark.lean), [partition](RichCircles/WalkPartition.lean), [signs](RichCircles/WalkSigns.lean) |
| §§10–11. The minority estimate (A) | [Uniform control](RichCircles/GridUniform.lean), [growth](ActualGrowth.lean), [conclusion](ActualTheorem.lean) |
| §12. Unit distances | [Rich incidences](QuantSample.lean), [choice of threshold](QuantBalance.lean), [transfer](QuantTransfer.lean) |
| Appendix A. Numerical estimates | [Windows](QWindow.lean), [tests](QTestsMain.lean), [clipping](QPathClip.lean), [bounds](QBudgetFinal.lean), [restoration](QRestore.lean), [integrated estimates](QIntegrated.lean), [determinants](QuantDet.lean) |

For the explicit result, start with `integrated_estimates` in [QuantComplete.lean](QuantComplete.lean). The intermediate requirements defined in [QuantRemaining.lean](QuantRemaining.lean) are discharged on the incidence graph. The final statements do not assume them.

The paper gives a polynomial partitioning proof of the transfer. Lean uses a sampled cutting, with the extra room in the threshold explained in §12.4. Both give the exponent in Corollary 1.3. The formalization checks the theorem statements by its own proofs. Section numbers in this guide refer to the paper titled above.

## Sources and acknowledgements

The [module list](modules.txt) identifies the 244 modules in the batch replay. The ZIP includes the Lean sources, pinned dependency information, scripts, reference outputs and checksums. The build downloads external dependencies separately.

Five files beginning with `QuantPartition` adapt parts of [OpenAI's unit-distance formalization](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Geometry/UnitDistances). Their headers identify the changes. See [the included Apache 2.0 license](QuantPartition-LICENSE.txt). [BatchReplay.lean](BatchReplay.lean) adapts Lean's LeanChecker by Kim Morrison and Sebastian Ullrich. See [the corresponding license](BatchReplay-LICENSE.txt).

The paper describes AI assistance in the research and formalization. The author acknowledges support from an NSERC Discovery Grant and from the National Research, Development and Innovation Office of Hungary through grant ADVANCED 156884.
