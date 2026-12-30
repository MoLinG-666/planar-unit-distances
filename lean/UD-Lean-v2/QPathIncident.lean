module
public import QPathBasics

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Paths
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 850000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) (v : Index m.K)

open ActualGrid
def rr (a s : ℝ) := match v with
  | .inl _ => Squares.R a s
  | .inr _ => bit (s < a)
def cc (a s : ℝ) := match v with
  | .inl _ => Squares.W a s
  | .inr _ => 1-bit (s < a)

omit [Nonempty P] in
lemma pair_laws {x y : P ⊕ Q} {a d : ℝ}
    (hz : (md v).ab (m.layout.Z x - m.layout.Z y) = Real.exp (-a))
    (hw : (md v).ab (m.layout.U x - m.layout.U y) = Real.exp d) :
    ∀ᵐ s ∂volume,
      (patterns v m.layout.Z s).E (fun i => bit (i x = i y)) = rr m v a s ∧
      (patterns v m.layout.U (-s)).E (fun i => bit (i x = i y)) = cc m v d s := by
  cases v with
  | inl w =>
    have hz' : ‖(w.embedding ∘ m.layout.Z) x - (w.embedding ∘ m.layout.Z) y‖ = Real.exp (-a) := by
      rw [Function.comp_apply,Function.comp_apply,←map_sub,NumberField.InfinitePlace.norm_embedding_eq]
      exact hz
    have hw' : ‖(w.embedding ∘ m.layout.U) x - (w.embedding ∘ m.layout.U) y‖ = Real.exp d := by
      rw [Function.comp_apply,Function.comp_apply,←map_sub,NumberField.InfinitePlace.norm_embedding_eq]
      exact hw
    apply Filter.Eventually.of_forall
    intro s
    rw [agreeOrd,agreeOrd,Squares.rowEq _ hz',Squares.colEq _ hw']
    exact ⟨rfl,rfl⟩
  | inr w =>
    filter_upwards [avoid a] with s hs
    simp only [patterns,pure_E,rtest hz,ctest hw,le_iff_lt_or_eq (a := s),or_iff_left hs,rr,cc]
    rw [←neg (s<d),not_lt]
    exact ⟨trivial,rfl⟩

def err (a s : ℝ) := match v with
  | .inl _ => Squares.failure a s
  | .inr _ => (0:ℝ)

def badT (e : P × Q) : Test P Q := fun t b => bit (bad t.1 t.2 (event b) e)
def phiT (e : P × Q) : Test P Q := fun t _ => bit (hit t.1 e) + bit (hit t.2 e) - 1

lemma inc_pair {x : P} {q : Q} (hx : G.edge x q) :
    let a := (m.layout.sampler π).order v (x,q)
    ∀ᵐ s ∂volume,
      (patterns v m.layout.Z s).E (fun i => bit (hit i (x,q))) = rr m v a s ∧
      (patterns v m.layout.U (-s)).E (fun i => bit (hit i (x,q))) = cc m v a s := by
  intro a
  have hz : (md v).ab (m.layout.Z (.inl x) - m.layout.Z (.inr q)) = Real.exp (-a) := by
    have he : m.layout.Z (.inl x) - m.layout.Z (.inr q) = m.layout.diff (x,q) := by
      rw [Layout.diff,ite_eq_left hx]; rfl
    rw [he]
    change _ = Real.exp (- -Real.log ((md v).ab (m.layout.diff (x,q))))
    rw [neg_neg,Real.exp_log ((md v).ab.pos (m.layout.diffNZ _))]
  have hw : (md v).ab (m.layout.U (.inl x) - m.layout.U (.inr q)) = Real.exp a := by
    have he : m.layout.U (.inl x) - m.layout.U (.inr q) = (m.layout.diff (x,q))⁻¹ := by
      rw [Layout.diff,ite_eq_left hx]; exact m.layout.reciprocal _ _ hx
    rw [he]
    change _ = Real.exp (-Real.log ((md v).ab (m.layout.diff (x,q))))
    rw [map_inv₀,Real.exp_neg,Real.exp_log ((md v).ab.pos (m.layout.diffNZ _))]
  exact pair_laws m v hz hw

lemma inc_laws {x : P} {q : Q} (hx : G.edge x q) :
    let a := (m.layout.sampler π).order v (x,q)
    ∀ᵐ s ∂volume, avg m.layout π v (phiT (x,q)) s = rr m v a s + cc m v a s - 1 ∧
      avg m.layout π v (badT (x,q)) s = err m v a s := by
  intro a
  filter_upwards [inc_pair m π v hx] with s h
  let A := fun i : PartitionBits (P ⊕ Q) => i (.inl x) = i (.inr q)
  let M := patterns v m.layout.Z s
  let N := patterns v m.layout.U (-s)
  change M.E (fun i => bit (A i)) = rr m v a s ∧ N.E (fun i => bit (A i)) = cc m v a s at h
  constructor
  · change (parallel M N).E (fun t => bit (A t.1)+bit (A t.2)-1) = _
    have hm : M.total = 1 := patterns_one _ _ _
    have hn : N.total = 1 := patterns_one _ _ _
    simp only [parE,Mass.sub,Mass.add,Mass.const,hm,hn,show (parallel M N).total = 1 from gridOne _ _ _ _,mul_one,h.1,h.2]
  · simp only [avg,badT,bit_event]
    change (parallel M N).E (fun i => bit (¬((A i.1 ↔ s<a) ∧ (A i.2 ↔ ¬s<a)))) = _
    simp only [neg ((A _ ↔ s<a) ∧ _),Mass.sub,Mass.const,
      show (parallel M N).total = 1 from gridOne _ _ _ _,mul_one]
    rw [parHit M N (fun i => A i ↔ s<a) (fun i => A i ↔ ¬s<a),
      correctness M (patterns_one _ _ _) A,correctness N (patterns_one _ _ _) A,h.1,h.2,neg]
    cases v
    · rfl
    · simp only [rr,cc,err,sub_self,abs_zero,sub_zero,mul_one]

lemma bad_int {x : P} {q : Q} (hx : G.edge x q) :
    Integrable (avg m.layout π v (badT (x,q))) := by
  suffices h : Integrable (err m v ((m.layout.sampler π).order v (x,q))) from
    h.congr ((inc_laws m π v hx).mono fun _ h => h.2.symm)
  cases v
  · exact Squares.failIntegrable _
  · exact integrable_zero _ _ _

lemma signed_int {x : P} {q : Q} (hx : G.edge x q) :
    Integrable (avg m.layout π v (phiT (x,q))) ∧
      (∫ s, avg m.layout π v (phiT (x,q)) s) = arch (2*β) v := by
  have he := (inc_laws m π v hx).mono (fun _ h => h.1)
  rw [integrable_congr he,integral_congr_ae he]
  cases v
  · exact Moment.signed_score _
  · simp only [rr,cc,arch,add_sub_cancel,sub_self]
    simp


omit [Fintype P] [Fintype Q] [Nonempty P] in
lemma neg_phi (e : P × Q) (t : Joint (P ⊕ Q)) (b : P × Q → Bool) :
    -(phiT e t b) ≤ badT e t b := by
  unfold badT phiT bad
  by_cases h : hit t.1 e <;> by_cases h' : hit t.2 e <;>
    by_cases h'' : event b e <;> norm_num [bit,h,h',h'']

lemma incident_le {x : P} {q : Q} (hx : G.edge x q) :
    incident m π (x,q) ≤ 2*β + failure m π (x,q) := by
  have h (u : Index m.K) :
      (∫ s in fullWindow m.layout π u, avg m.layout π u (phiT (x,q)) s) ≤
        arch (2*β) u + ∫ s in (fullWindow m.layout π u)ᶜ, avg m.layout π u (badT (x,q)) s := by
    have hu := signed_int m π u hx
    have k : (∫ s in (fullWindow m.layout π u)ᶜ, -avg m.layout π u (phiT (x,q)) s) ≤
        ∫ s in (fullWindow m.layout π u)ᶜ, avg m.layout π u (badT (x,q)) s := by
      apply setIntegral_mono hu.1.neg.integrableOn (bad_int m π u hx).integrableOn
      intro s
      unfold avg
      rw [Pi.neg_apply,←neg_one_mul,←Mass.mul]
      simp only [neg_one_mul]
      exact Mass.mono _ fun t => neg_phi _ t _
    rw [integral_neg] at k
    rw [←hu.2,←integral_add_compl (measWindow m.layout π u) hu.1]
    linarith only [k]
  have a := (weights m.primes).mono h
  rw [Mass.add,archAverage] at a
  exact a

lemma mean_bad (S : Set ℝ) :
    G.inc.E (fun e => ∫ s in S, avg m.layout π v (badT e) s) =
      ∫ s in S, avg m.layout π v (I G) s := by
  let F := fun e : P × Q => if G.edge e.1 e.2 then avg m.layout π v (badT e) else (fun _ => (0:ℝ))
  have hi (e : P × Q) : IntegrableOn (F e) S := by
    unfold F
    split
    · exact (bad_int m π v ‹_›).integrableOn
    · exact (integrable_zero _ _ _).integrableOn
  refine Eq.trans (b := G.inc.E fun e => ∫ s in S, F e s) ?_ ?_
  · apply Layout.incCongr
    intro x q hx
    simp only [F,hx,ite_true]
  rw [←law_int _ _ F hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  unfold avg I Edge.failure
  rw [swapLaw]
  apply Layout.incCongr
  intro x q hx
  simp only [F,hx,ite_true]
  rfl

lemma mean_failure : G.inc.E (failure m π) = tailI m.layout π := by
  unfold tailI
  simp_rw [←mean_bad]
  rw [swapLaw]
  rfl

end RichCircles.Quant.Paths
end
