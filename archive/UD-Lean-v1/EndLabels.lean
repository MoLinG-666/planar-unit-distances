module
public import EndCount

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic.Finish
open MeasureTheory Walk Finset Filter GridPatterns Topology
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {p : Params}

variable {T : Type} [Fintype T]
def I (t i : T) := bit (i ≠ t)
def b (i j : T) := bit (i ≠ j)
def co (t i j : T) := bit (i ≠ t ∧ j ≠ t)
omit [Fintype T] in
lemma basic (t i j : T) :
    b i j ≤ I t i + I t j ∧ I t i + I t j ≤ b i j + 2*co t i j := by
  by_cases x : i=t
  · subst i;by_cases y : j=t <;> norm_num [b,I,co,bit,y,eq_comm (a := t) (b := j)]
  by_cases y : j=t
  · subst j;norm_num [b,I,co,bit,x]
  by_cases h : i=j
  · subst i; norm_num [b,I,co,bit,y]
  norm_num [b,I,co,bit,x,y,h]
omit [Fintype T] in
lemma local1 (t i j k : T) :
    2*I t j ≤ I t i + I t k + 2*co t i j + 2*co t k j + 2*pathScore i j k := by
  have h : 2*pathScore i j k = b i j + b k j - 2*b i k := by
    unfold pathScore
    have e (x y : T) : eqScore x y = 1-b x y := by
      by_cases h : x=y <;> simp [eqScore,b,bit,h]
    rw [e,e,e,show b j k = b k j by simp [b,ne_comm]];ring
  linarith only [h,(basic t i j).2,(basic t k j).2,(basic t i k).1]

omit [Fintype T] in
lemma local2 (t i j k : T) (a d : ℝ) :
    2*I t j ≤ |a-d| + (2*co t i j + |b i j-a|) + (2*co t k j + |b k j-d|) + 2*pathScore i j k := by
  have h : 2*pathScore i j k = b i j + b k j - 2*b i k := by
    have e (x y : T) : eqScore x y = 1-b x y := by
      by_cases h : x=y <;> simp [eqScore,b,bit,h]
    rw [pathScore,e,e,e,show b j k = b k j by simp [b,ne_comm]];ring
  have r : b i k + I t j - co t i j - co t k j ≤ max (b i j) (b k j) := by
    have t0 : b i k ≤ max (b i j) (b k j) := by
      by_cases a : i=j
      · subst i
        rw [show b j k = b k j by simp [b,ne_comm]]
        exact le_max_right _ _
      exact (bit_le _).trans ((bit_of a).ge.trans (le_max_left _ _))
    rcases eq_or_ne j t with nh|nh
    · subst j;simpa [I,co,bit] using t0
    rcases eq_or_ne i t with l|l
    · subst i
      rcases eq_or_ne k t with m|m
      · subst k; norm_num [I,co,b,bit,nh,Ne.symm nh]
      have q : co t k j = 1 := bit_of ⟨m,nh⟩
      linarith only [q,t0,show I t j ≤ 1 from bit_le _,show 0 ≤ co t t j from bit_nn _]
    have q : co t i j = 1 := bit_of ⟨l,nh⟩
    linarith only [q,t0,show I t j ≤ 1 from bit_le _,show 0 ≤ co t k j from bit_nn _]
  rcases max_choice (b i j) (b k j) with x|x
  · linarith only [r,x,h,le_abs_self (a-d),le_abs_self (b i j-a),neg_le_abs (b k j-d)]
  · linarith only [r,x,h,neg_le_abs (a-d),neg_le_abs (b i j-a),le_abs_self (b k j-d)]

abbrev Labels (P Q : Type) := PartitionBits (P ⊕ Q)
namespace ExpansionData
variable (e : Expansion G p)
def key (e : Expansion G p) (i : Labels P Q) :=
  (e.agreement (fun x => i (.inl x)) (fun q => i (.inr q))).choose
def miss (e : Expansion G p) (x : P ⊕ Q) (i : Labels P Q) := I (key e i) (i x)
def joint (e : Expansion G p) (x : P × Q) (i : Labels P Q) :=
  co (key e i) (i (.inl x.1)) (i (.inr x.2))
def gapB (x : P × Q) (i : Labels P Q) := b (i (.inl x.1)) (i (.inr x.2))
def D (e : Expansion G p) (i : Labels P Q) :=
  Edge.mass G (fun x => i (.inl x) ≠ key e i) (fun q => i (.inr q) ≠ key e i)

lemma control (i : Labels P Q) : D e i ≤ p.H*G.inc.E (fun x => gapB x i) :=
  (e.agreement (fun x => i (.inl x)) (fun q => i (.inr q))).choose_spec

lemma individual (x : P ⊕ Q) : ∃ k : ℝ, 0 < k ∧ ∀ i, k*miss e x i ≤ D e i := by
  cases x with
  | inl x =>
    refine ⟨G.wp x,div_pos (G.dx_pos x) G.edge_pos,fun i => ?_⟩
    rw [D,Edge.massEq]
    apply le_trans _ (le_add_of_nonneg_right (G.κ.nonneg fun _ => bit_nn _))
    exact single_le_sum (f := fun y => G.wp y * miss e (.inl y) i)
      (fun y _ => mul_nonneg (G.wp_nn _) (bit_nn _)) (mem_univ _)
  | inr q =>
    refine ⟨G.wq q,div_pos (G.dq_pos q) G.edge_pos,fun i => ?_⟩
    rw [D,Edge.massEq]
    apply le_trans _ (le_add_of_nonneg_left (G.μ.nonneg fun _ => bit_nn _))
    exact single_le_sum (f := fun r => G.wq r * miss e (.inr r) i)
      (fun r _ => mul_nonneg (G.wq_nn _) (bit_nn _)) (mem_univ _)

end ExpansionData
end RichCircles.Cuts.Arithmetic.Finish
end
