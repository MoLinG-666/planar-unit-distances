module
public import QuantDiscWindow
public import ActualGrowth

/-! Comparison with the actual patterns and labels of a number-field layout. -/
@[expose] public section
noncomputable section
namespace RichCircles.Quant.Disc
open Cuts Cuts.Arithmetic Cuts.Arithmetic.Layout Cuts.Arithmetic.Layout.ChartsAt
open Cuts.GridPatterns Cuts.Squares Walk Finset NumberField MeasureTheory
open scoped Classical

private lemma restrict_gap {V X Y : Type} [Fintype V] [DecidableEq V] (p : Mass X) (q : Mass Y)
    (f : X → V) (g : Y → V) (c : V → Cell) (s : Finset Cell) :
    gap p q (c ∘ f) (c ∘ g) s ≤
    ∑ j ∈ univ.image (Mesh.key (V := V)),
      (Cuts.cell p (fun i => Mesh.key (encode c (f i))) j -
        Cuts.cell q (fun i => Mesh.key (encode c (g i))) j)^2 := by
  let a := s ∩ univ.image c
  let k := fun j : Cell => Mesh.key (fun y => decide (j = c y))
  have hk : Set.InjOn k a := by
    intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_inter.mp hi).2
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_inter.mp hj).2
    exact (recover c x y).mp ((Mesh.key_eq _ _).mp he)
  have sub : a.image k ⊆ univ.image (Mesh.key (V := V)) :=
    image_subset_iff.mpr fun _ _ => mem_image_of_mem _ (mem_univ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  rw [sum_image hk]
  have eqn : gap p q (c ∘ f) (c ∘ g) s = gap p q (c ∘ f) (c ∘ g) a := by
    symm
    apply sum_subset inter_subset_left
    intro j hj hja
    have h : ∀ y, c y ≠ j := fun y hy => hja (mem_inter.mpr ⟨hj,mem_image.mpr ⟨y,mem_univ _,hy⟩⟩)
    simp only [prob,Function.comp_apply,bit_not (h _),Mass.const,zero_mul,sub_self,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  rw [eqn]
  apply le_of_eq
  apply sum_congr rfl
  intro j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_inter.mp hj).2
  change _ = (Cuts.cell p (fun i => Mesh.key (encode c (f i))) (Mesh.key (encode c x)) -
      Cuts.cell q (fun i => Mesh.key (encode c (g i))) (Mesh.key (encode c x)))^2
  simp only [prob,Cuts.cell,Mesh.key_eq,recover,Function.comp_apply]

private lemma shift {V X : Type} (F : V → ℂ) (f : X → V) (z m u : ℂ) :
    square (fun i => F (f i) - z) m (u+m*z) = square F m u ∘ f := by
  have h (i : X) : m * (F (f i) - z) + (u+m*z) = m*F (f i)+u := by ring
  funext i
  simp only [square,h,Function.comp_apply]

variable {P Q K : Type} [Fintype P] [Fintype Q] [Field K] [NumberField K]
variable {G : Graph P Q} (l : Layout G K) (π : Partition Q) (v : InfinitePlace K)

private lemma pattern_min {V : Type} [Fintype V] (z : V → K) (s : ℝ)
    (f : PartitionBits V → ℝ) :
    ∃ ω, f (encoded (v.embedding ∘ z) s ω) ≤ (patterns (.inl v) z s).E f := by
  let t := encoded (v.embedding ∘ z) s
  let A := univ.filter fun i => i ∈ Set.range t
  have hn : A.Nonempty := ⟨t 0, mem_filter.mpr ⟨mem_univ _, 0, rfl⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image A f hn
  obtain ⟨ω,rfl⟩ := (mem_filter.mp hi).2
  refine ⟨ω,levelFloor frames t f _ (patterns_one (.inl v) z s) ?_⟩
  exact fun τ => hmin (t τ) (mem_filter.mpr ⟨mem_univ _,τ,rfl⟩)

private lemma embedded_edge {x : P} {i : Q} (h : G.edge x i) :
    (l.Z' v (.inl x)-l.Z' v (.inr i)) * (l.U' v (.inl x)-l.U' v (.inr i)) = 1 := by
  change (v.embedding (l.z x)-v.embedding (l.u i)) *
    (v.embedding (l.w x)-v.embedding (l.b i)) = 1
  rw [←map_sub,←map_sub,←map_mul,l.reciprocal x i h,mul_inv_cancel₀ (l.nz _ _ h),map_one]

def actual (e : Inc G) : GroupData Q P where
  ν := toMass (G.group π e.val)
  p j := toMass (G.points (centerOf e.property j))
  unit := toMass_unit _
  norm _ := toMass_unit _
  c j := l.Z' v (.inr (centerOf e.property j)) - l.Z' v (.inl e.val.1)
  b j := l.U' v (.inr (centerOf e.property j)) - l.U' v (.inl e.val.1)
  z j x := l.Z' v (.inl (pointOf e.property j x)) - l.Z' v (.inl e.val.1)
  w j x := l.U' v (.inl (pointOf e.property j x)) - l.U' v (.inl e.val.1)
  prod j := by
    rw [← neg_sub (l.Z' v (.inl e.val.1)), ← neg_sub (l.U' v (.inl e.val.1)), neg_mul_neg]
    exact embedded_edge l v (ce e.property j)
  edge j x := by
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact embedded_edge l v (pe e.property j x)

def discrepancy (e : Inc G) (j : Q) (r : PartitionBits (P ⊕ Q)) :=
  lossAt G π r e.val (centerOf e.property j)

lemma dnn (e : Inc G) (j : Q) (r : PartitionBits (P ⊕ Q)) :
    0 ≤ discrepancy π e j r := sum_nonneg fun _ _ => sq_nonneg _

def meanAt (e : Inc G) (j : Q) (z : P ⊕ Q → K) (s : ℝ) :=
  (patterns (.inl v) z s).E (discrepancy π e j)

lemma mean_nn (e : Inc G) (j : Q) (z : P ⊕ Q → K) (s : ℝ) : 0 ≤ meanAt π v e j z s :=
  Mass.nn _ (dnn π e j)

lemma mean_meas (e : Inc G) (j : Q) (z : P ⊕ Q → K) : Measurable (meanAt π v e j z) :=
  patterns_meas _ _ _

private lemma realize (e : Inc G) (j : Q) (z : P ⊕ Q → K) (s d : ℝ) (hs : meanAt π v e j z s ≤ d) :
    atLevel (toMass (G.group π e.val)) (toMass (G.points (centerOf e.property j)))
      (fun y => v.embedding (z (.inr (centerOf e.property y))) - v.embedding (z (.inl e.val.1)))
      (fun x => v.embedding (z (.inl (pointOf e.property j x))) - v.embedding (z (.inl e.val.1))) s d := by
  obtain ⟨ω,hω⟩ := pattern_min v z s (discrepancy π e j)
  let m := scale s ω.1
  let u := offset ω.2
  let F := v.embedding ∘ z
  let f := fun y => (Sum.inr (α := P) (centerOf e.property y))
  let g := fun x => (Sum.inl (β := Q) (pointOf e.property j x))
  let a := v.embedding (z (.inl e.val.1))
  refine ⟨m,u+m*a,scaledNorm s ω.1,fun t => ?_⟩
  refine le_trans ?_ (hω.trans hs)
  change gap _ _ (square (fun i => F (f i) - a) m (u+m*a))
    (square (fun i => F (g i) - a) m (u+m*a)) t ≤ _
  rw [shift,shift]
  exact (restrict_gap _ _ f g (square F m u) t).trans_eq (comp π e.property (encoded F s ω) j)

def D (e : Inc G) (j : Q) (s : ℝ) := meanAt π v e j l.Z s + meanAt π v e j l.U (-s)

lemma Dnn (e : Inc G) (j : Q) (s : ℝ) : 0 ≤ D l π v e j s :=
  add_nonneg (mean_nn _ _ _ _ _ _) (mean_nn _ _ _ _ _ _)

lemma Dint (e : Inc G) (j : Q) (a b : ℝ) : IntegrableOn (D l π v e j) (Set.Icc a b) := by
  obtain ⟨r,_,hr⟩ := exists_max_image univ (discrepancy π e j) univ_nonempty
  have h (z : P ⊕ Q → K) (s : ℝ) : meanAt π v e j z s ≤ discrepancy π e j r := by
    apply le_trans (Mass.mono _ (g := fun _ => discrepancy π e j r) (fun i => hr i (mem_univ _)))
    rw [Mass.const,patterns_one,mul_one]
  have hi : IntegrableOn (fun _ => 2 * discrepancy π e j r) (Set.Icc a b) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  exact hi.mono_nonneg ((mean_meas π v e j l.Z).add
    ((mean_meas π v e j l.U).comp measurable_id.neg)).aestronglyMeasurable
    (Filter.Eventually.of_forall (Dnn l π v e j))
    (Filter.Eventually.of_forall fun s => (add_le_add (h l.Z s) (h l.U (-s))).trans_eq (two_mul _).symm)

lemma actual_window (e : Inc G) (a b : ℝ) : (actual l π v e).Window (Set.Icc a b) (D l π v e) where
  pos := Dnn l π v e
  int j := Dint l π v e j a b
  row j s _ := realize π v e j l.Z s _ (le_add_of_nonneg_right (mean_nn π v e j l.U (-s)))
  col j s _ := realize π v e j l.U (-s) _ (le_add_of_nonneg_left (mean_nn π v e j l.Z s))

end RichCircles.Quant.Disc
end
