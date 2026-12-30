module
public import QPathRecovery
public import QTailBounds
public import QTestsCov

/-! Both path laws, including their original probability of repeated endpoints. -/

@[expose] public section
noncomputable section
namespace RichCircles.Quant.Budget
open Cuts Walk Cuts.Arithmetic Cuts.GridPatterns Cuts.Arithmetic.Edge MeasureTheory Disc
open scoped Classical
set_option maxHeartbeats 1200000
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}
  (m : Reduction.Model G) (π : Partition Q) 
open Paths Tail ActualGrid
set_option linter.unusedSectionVars false

/-- Results for test functions in one window aggregate over any finite law. -/
lemma total_law {I : Type} [Fintype I] (p : Law I) (F : I → Test P Q) :
    total m.layout π (fun t b => p.E (fun i => F i t b)) =
      p.E (fun i => total m.layout π (F i)) := by
  unfold ActualGrid.total
  change (weights m.primes).E (fun u => A m π u (fun t b => p.E (fun i => F i t b))) = _
  simp_rw [A_law]
  rw [swapLaw]
  rfl

lemma total_sub (F H : Test P Q) :
    total m.layout π (fun t b => F t b - H t b) =
      total m.layout π F - total m.layout π H := by
  change (weights m.primes).E (fun u => A m π u (fun t b => F t b - H t b)) = _
  simp_rw [A_sub]
  rw [Mass.sub]
  rfl

lemma total_const (a : ℝ) : total m.layout π (fun _ _ => a) = a*T m π := by
  unfold ActualGrid.total T
  rw [←Mass.mul]
  apply Mass.cong
  intro u
  simp only [avg,Mass.const,gridOne,mul_one,window,setIntegral_const,Real.volume_real_Icc,
    smul_eq_mul,max_eq_left (sub_nonneg.mpr (ordered m π u)),mul_comm]

lemma central_repeat (x q : P ⊕ Q) : central m π x q x ≤ 2*T m π := by
  rw [←total_const]
  apply total_mono
  intro t b
  rw [repeat_score,repeat_score]
  linarith only [bit_nn (t.1 x=t.1 q),bit_nn (t.2 x=t.2 q)]

lemma bd_repeat (Ω : Mass (Lab P Q)) (x q : P ⊕ Q) : Ω.E (testScore x q x) ≤ Ω.total := by
  exact Ω.mono fun i => (repeat_score x q i).trans_le (sub_le_self _ (bit_nn _))

def D (u : Tag P Q) := match u with
  | .inl i => defect m π i.1 (i.2,i.1.2)
  | .inr _ => 0
def farI (x : P ⊕ Q) := (farM m π).E (miss G x)
def farC (e : P × Q) := (farM m π).E (both G e)
def term (u : Tag P Q) := central m π (src u) (via u) (dst u)
def test (u : Tag P Q) := testScore (src u) (via u) (dst u)
def repCost (x : P ⊕ Q) := 3*(T m π + m.S/sigma) + 2*farI m π x
def rep (u : Tag P Q) := repCost m π (via u) * bit (src u = dst u)

lemma farI0 (x : P ⊕ Q) : 0 ≤ farI m π x := Mass.nn _ fun _ => bit_nn _
lemma farC0 (e : P × Q) : 0 ≤ farC m π e := Mass.nn _ fun _ => bit_nn _

lemma left_co (u : Tag P Q) (i : Lab P Q) :
    Finish.co (QWin.dom G i) (i (src u)) (i (via u)) = both G (left u) i := by
  cases u
  · rfl
  · unfold Tail.both Finish.co
    exact congrArg bit (propext and_comm)

lemma right_co (u : Tag P Q) (i : Lab P Q) :
    Finish.co (QWin.dom G i) (i (dst u)) (i (via u)) = both G (right u) i := by
  cases u
  · rfl
  · unfold Tail.both Finish.co
    exact congrArg bit (propext and_comm)

lemma linear (u : Tag P Q) :
    2*farI m π (via u) ≤ farI m π (src u) + farI m π (dst u) +
      2*farC m π (left u) + 2*farC m π (right u) + 2*(farM m π).E (test u) := by
  have h (i : Lab P Q) :
      2*miss G (via u) i ≤ miss G (src u) i + miss G (dst u) i +
      2*both G (left u) i + 2*both G (right u) i + 2*test u i := by
    rw [←left_co,←right_co]
    exact Finish.local1 _ _ _ _
  have a := (farM m π).mono h
  simp only [Mass.mul,Mass.add] at a
  exact a

def active (G : Graph P Q) (u : Tag P Q) :=
  G.edge (left u).1 (left u).2 ∧ G.edge (right u).1 (right u).2

lemma clip_distinct (u : Tag P Q) (hu : active G u) (hd : src u ≠ dst u) :
    term m π u + 2*tails m π (src u) (via u) (dst u) + D m π u ≤
      Paths.cost m π (left u) + Paths.cost m π (right u) := by
  cases u with
  | inl i => exact clipP m π hu.1 hu.2 (fun h => hd (congrArg Sum.inl h))
  | inr i =>
    rw [D,add_zero]
    exact clipQ m π hu.1 hu.2 (fun h => hd (congrArg Sum.inr h))

lemma D_repeat (u : Tag P Q) (h : src u = dst u) : D m π u ≤ T m π := by
  cases u with
  | inl i =>
    rcases i with ⟨⟨x,q⟩,y⟩
    have e : x = y := Sum.inl.inj h
    subst y
    exact defect_repeat m π (x,q)
  | inr _ => exact T_nonneg _ _

/-- The charge on a repeat only involves a middle vertex. -/
lemma one (h : High G) (hb : (bdM m π).total ≤ m.S/sigma) (u : Tag P Q) (hu : active G u) :
    term m π u + 2*(bdM m π).E (test u) + D m π u + 2*farI m π (via u) ≤
      Paths.cost m π (left u) + Paths.cost m π (right u) + farI m π (src u) + farI m π (dst u) +
      2*farC m π (left u) + 2*farC m π (right u) + rep m π u := by
  by_cases hd : src u = dst u
  · have ht : term m π u ≤ 2*T m π := by rw [term,←hd]; exact central_repeat _ _ _ _
    have hb' : (bdM m π).E (test u) ≤ m.S/sigma := by
      rw [test,←hd]; exact (bd_repeat _ _ _).trans hb
    have hs := (show 0 ≤ (bdM m π).total from Mass.nn _ fun _ => zero_le_one).trans hb
    rw [rep,bit_of hd,mul_one,repCost]
    linarith only [ht,hb',hs,D_repeat m π u hd,Paths.cost_nonneg m π (left u),Paths.cost_nonneg m π (right u),
      farI0 m π (src u),farI0 m π (dst u),farC0 m π (left u),farC0 m π (right u)]
  have k := clip_distinct m π u hu hd
  rw [←tail_eq m π h, pool_split m π h] at k
  rw [rep,bit_not hd,mul_zero]
  unfold test
  have b := linear m π u
  unfold test at b
  linarith only [k,b]

end RichCircles.Quant.Budget
end
