module
public import ActualAccuracy
public import ActualGrowth

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open Topology
namespace Pick
variable {δ H γ b : ℝ}
namespace Accurate
variable (a : Accurate G γ δ) (l : Large H γ)
def param : Params where
  H := H
  δ := δ
  ρ := δ
  τ := Real.sqrt (δ+δ)
  η := modulus (normal γ) γ (1/G.dQ) (2*H*Real.sqrt (δ+δ))
  hH := by linarith only [l.H32]
  hd := a.pos.le
  hr := a.pos.le
  hr1 := by linarith only [a.cap]
  ht := Real.sqrt_nonneg _
  he := by
    have x : 0 < H := by linarith only [l.H32]
    have := G.posQ
    unfold modulus normal
    positivity
omit [Nonempty P] in
lemma scale : Scale (a.param l) := Scale.of_sqrt l.H32
  (add_pos a.pos a.pos) (show δ+δ ≤ 1/32 by linarith only [a.cap]) rfl
lemma existsReady : ∃ π, Ready G (a.param l) π :=
  partitionReady G _ a.pos (show δ < 1/2 by linarith only [a.cap]) a.rep a.rate
def stage (a : Accurate G γ δ) (l : Large H γ) {α β : ℝ} (h : Maximal G.edge α β γ) (M : Reduction.Model G) : Stage where
  K := M.K
  P := P
  Q := Q
  G := G
  layout := M.layout
  part := (a.existsReady l).choose
  par := a.param l
  ready := (a.existsReady l).choose_spec
  scale := a.scale l
  localData v := M.layout.localData _ v (a.existsReady l).choose_spec
    (h.expand l a.hd rfl) (a.scale l)
end Accurate

lemma bandLimit (s : ℕ → Stage) (h : Tendsto (fun n => (s n).par.τ) atTop (𝓝 0))
    (M : ℝ) (hm : 0 < M) : ∃ k : ℝ, ∀ᶠ n in atTop, Nonempty (Bands (s n).input.sys k M) := by
  have t : Tendsto (fun n => (s n).par.τ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n => (s n).scale.pos⟩
  have r : Tendsto (fun n => Real.log (1/(s n).par.τ)) atTop atTop := by
    simp only [one_div]; exact Real.tendsto_log_atTop.comp t.inv_tendsto_nhdsGT_zero
  refine ⟨Mesh.count (Layout.diameterCap M),?_⟩
  filter_upwards [r.eventually (eventually_ge_atTop (room M))] with n hn
  exact (s n).bands hm hn

namespace Run
variable (r : Run b)
abbrev Models := ∀ n, Reduction.Model (r.G n)
lemma models : Nonempty r.Models := ⟨fun n => ((r.j n).realize r.hb).some⟩
variable (M : r.Models) {off : ℕ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (ha : ∀ n, Accurate (r.G (n+off)) (gamma b) (d n)) (l : Large H (gamma b))
def steps (M : r.Models) (ha : ∀ n, Accurate (r.G (n+off)) (gamma b) (d n)) (l : Large H (gamma b)) (n : ℕ) := (ha n).stage l ((r.j (n+off)).maxGraph r.hb) (M (n+off))
def proof (M : r.Models) (ha : ∀ n, Accurate (r.G (n+off)) (gamma b) (d n)) (l : Large H (gamma b)) (hd : Tendsto d atTop (𝓝 0)) : GraphSequence where
  stage := r.steps M ha l
  H := H
  C := normal (gamma b)
  γ := gamma b
  positive := gamma0 r.hb
  fixed _ := rfl
  shrink := by
    change Tendsto (fun n => d n+d n) atTop (𝓝 0)
    simpa only [add_zero] using hd.add hd
  threshold _ := rfl
  small _ := rfl
  bands := bandLimit (r.steps M ha l) (by
    change Tendsto (fun n => Real.sqrt (d n+d n)) atTop (𝓝 0)
    simpa only [add_zero,Real.sqrt_zero] using (hd.add hd).sqrt)
end Run
end Pick

end RichCircles.Cuts.Arithmetic
end
