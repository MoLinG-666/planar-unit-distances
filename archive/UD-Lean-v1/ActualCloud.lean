module
public import ActualMesh

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


open NumberField Mesh
open Real (exp log)
namespace Layout
variable [Field K] [NumberField K] (l : Layout G K)
def Z' (v : InfinitePlace K) := v.embedding ∘ l.Z
def U' (v : InfinitePlace K) := v.embedding ∘ l.U

omit [Nonempty P] in
lemma normZ (v : InfinitePlace K) (x : P) (q : Q) :
    ‖l.Z' v (.inl x)-l.Z' v (.inr q)‖ = v (l.z x-l.u q) := by
  change ‖v.embedding (l.z x) - v.embedding (l.u q)‖ = _
  rw [← map_sub,InfinitePlace.norm_embedding_eq]
omit [Nonempty P] in
lemma prodD (v : InfinitePlace K) (t : ℝ) {x : P} {q : Q} (h : G.edge x q) :
    distAt (l.Z' v) t (.inl x) (.inr q) * distAt (l.U' v) (-t) (.inl x) (.inr q) = 1 := by
  have e : ‖l.U' v (.inl x)-l.U' v (.inr q)‖ = (v (l.z x-l.u q))⁻¹ := by
    change ‖v.embedding (l.w x)-v.embedding (l.b q)‖ = _
    rw [← map_sub,InfinitePlace.norm_embedding_eq,l.reciprocal _ _ h]
    exact map_inv₀ v.val _
  have hp : 0 < v (l.z x-l.u q) := v.val.pos (l.nz x q h)
  rw [distAt,distAt,l.normZ,e,Real.exp_neg]
  field_simp

variable (π : Partition Q) (v : InfinitePlace K) (m M : ℝ)
variable (r c : PartitionBits (P ⊕ Q))

def diameterCap (M : ℝ) := exp (16*M) + 6
structure ChartsAt : Prop where
  z : Fine (l.Z' v) (m+8*M) r
  w : Fine (l.U' v) (-(m+8*M)) c

variable {l π v m M r c} {x : P} {q : Q}
namespace ChartsAt

variable (d : l.ChartsAt v m M r c) (h : G.edge x q)
def centerOf (_h : G.edge x q) (i : Q) := if G.edge x i then i else q
def pointOf (h : G.edge x q) (i : Q) (y : P) := if G.edge y (centerOf h i) then y else x
omit [Nonempty P] in
lemma ce (i : Q) : G.edge x (centerOf h i) := by unfold centerOf; split <;> assumption
omit [Nonempty P] in
lemma pe (i : Q) (y : P) : G.edge (pointOf h i y) (centerOf h i) := by
  unfold pointOf; split
  · assumption
  · exact ce h i

variable (π : Partition Q)
def region {V : Type} [Fintype V] (i : PartitionBits V) (F : V → Prop) :=
  (univ.filter F).image (fun y => Mesh.key (i y))

lemma near {V : Type} [Fintype V] {i : PartitionBits V} {F : V → Prop} {y : V}
    (hy : Mesh.key (i y) ∈ region i F) : ∃ z, F z ∧ i y = i z := by
  obtain ⟨z,hz,e⟩ := mem_image.mp hy
  exact ⟨z,(mem_filter.mp hz).2,(Mesh.key_eq _ _).mp e.symm⟩

lemma atLo {V : Type} [Fintype V] {z : V → ℂ} {t D : ℝ} {i : PartitionBits V}
    (a : Fine z t i) (y x : V)
    (hh : Mesh.key (i y) ∈ region i (fun b => 1 ≤ distAt z t b x ∧ distAt z t b x ≤ D)) :
    1/2 ≤ distAt z t y x := by
  obtain ⟨b,hb,e⟩ := near (i := i) (y := y) hh
  linarith only [hb.1,a.close b y e.symm,Mesh.tri z t b y x]

lemma atHi {V : Type} [Fintype V] {z : V → ℂ} {t : ℝ} {i : PartitionBits V}
    (a : Fine z t i) (y x : V) (D : ℝ)
    (hh : Mesh.key (i y) ∈ region i (fun b => distAt z t b x ≤ D)) :
    distAt z t y x ≤ D+1 := by
  obtain ⟨b,hb,e⟩ := near (i := i) (y := y) hh
  linarith only [hb,a.close y b e,Mesh.tri z t y b x]

def cloud (d : l.ChartsAt v m M r c) (h : G.edge x q) : Cloud where
  Q := Q
  X := P
  ν := toMass (G.group π (x,q))
  points i := toMass (G.points (centerOf h i))
  unit := toMass_unit _
  norm _ := toMass_unit _
  a i := distAt (l.Z' v) (m+8*M) (.inl x) (.inr (centerOf h i))
  b i := distAt (l.U' v) (-(m+8*M)) (.inl x) (.inr (centerOf h i))
  z i y := distAt (l.Z' v) (m+8*M) (.inl (pointOf h i y)) (.inl x)
  w i y := distAt (l.U' v) (-(m+8*M)) (.inl (pointOf h i y)) (.inl x)
  r i y := distAt (l.Z' v) (m+8*M) (.inl (pointOf h i y)) (.inr (centerOf h i))
  s i y := distAt (l.U' v) (-(m+8*M)) (.inl (pointOf h i y)) (.inr (centerOf h i))
  pa _ := Mesh.pos _ _ _ _
  pr _ _ := Mesh.pos _ _ _ _
  ps _ _ := Mesh.pos _ _ _ _
  prod i := l.prodD _ _ (ce h i)
  chord i y := l.prodD _ _ (pe h i y)
  triZ i y := by
    rw [Mesh.symm (l.Z' v) _ (.inl x) (.inr _)]
    exact Mesh.tri _ _ _ _ _
  triW i y := by
    rw [Mesh.symm (l.U' v) _ (.inl (pointOf h i y)) (.inl x)]
    exact Mesh.tri _ _ _ _ _
  otherTri _ _ := Mesh.tri _ _ _ _ _
  row i := Mesh.key (r (.inr (centerOf h i)))
  col i := Mesh.key (c (.inr (centerOf h i)))
  rowP i y := Mesh.key (r (.inl (pointOf h i y)))
  colP i y := Mesh.key (c (.inl (pointOf h i y)))
  A := region r (fun y => 1 ≤ distAt (l.Z' v) (m+8*M) y (.inl x) ∧
        distAt (l.Z' v) (m+8*M) y (.inl x) ≤ diameterCap M)
  B := region c (fun y => distAt (l.U' v) (-(m+8*M)) y (.inl x) ≤ 1)
  disk := region c (fun y => distAt (l.U' v) (-(m+8*M)) y (.inl x) ≤ 6)
  zNear i y hy := atLo (D := diameterCap M) d.z (.inl (pointOf h i y)) (.inl x) hy
  wNear i y hy := by
    simpa only [show (1:ℝ)+1=2 by norm_num] using atHi d.w (.inl (pointOf h i y)) (.inl x) 1 hy
  close i y hy := d.z.close _ _ ((Mesh.key_eq _ _).mp hy)
  cover i hi := by
    apply mem_image.mpr
    refine ⟨Sum.inr (centerOf h i),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    rw [Mesh.symm]; exact hi
  diskBound i y hy := by
    simpa only [show (6:ℝ)+1=7 by norm_num] using atHi d.w (.inl (pointOf h i y)) (.inl x) 6 hy
  centreBound i hi := by
    rw [Mesh.symm]
    simpa only [show (6:ℝ)+1=7 by norm_num] using atHi d.w (.inr (centerOf h i)) (.inl x) 6 hi
end ChartsAt
end Layout

end RichCircles.Cuts.Arithmetic
end
