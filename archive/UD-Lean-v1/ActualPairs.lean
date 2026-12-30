module
public import ActualMark

@[expose] public section
noncomputable section
namespace RichCircles.Cuts.Arithmetic
open MeasureTheory Walk Finset Filter GridPatterns
open scoped Classical
variable {P Q K : Type} [Fintype P] [Fintype Q] [Nonempty P]
variable {G : Graph P Q} {π : Partition Q} {p : Params}


namespace Edge
abbrev Tag (P Q : Type) := ((P × Q) × P) ⊕ ((P × Q) × Q)
def lawT (G : Graph P Q) (π : Partition Q) : Law (Tag P Q) where
  E f := (1/2)*(G.inc.E (fun e => (G.points e.2).E (fun y => f (.inl (e,y)))) +
    G.inc.E (fun e => (G.group π e).E (fun r => f (.inr (e,r)))))
  const c := by simp only [Law.const];ring
  add := by intros; simp only [Law.add];ring
  scale := by intros; simp only [Law.scale];ring
  mono h := mul_le_mul_of_nonneg_left (add_le_add
    (G.inc.mono fun e => (G.points e.2).mono fun y => h (.inl (e,y)))
    (G.inc.mono fun e => (G.group π e).mono fun r => h (.inr (e,r)))) (by norm_num)

def left : Tag P Q → P × Q := Sum.elim Prod.fst Prod.fst
def right : Tag P Q → P × Q :=
  Sum.elim (fun t => (t.2,t.1.2)) (fun t => (t.1.1,t.2))
def src : Tag P Q → P ⊕ Q :=
  Sum.elim (fun t => .inl t.1.1) (fun t => .inr t.1.2)
def via : Tag P Q → P ⊕ Q :=
  Sum.elim (fun t => .inr t.1.2) (fun t => .inl t.1.1)
def dst : Tag P Q → P ⊕ Q :=
  Sum.elim (fun t => .inl t.2) (fun t => .inr t.2)

variable {T : Type} [Fintype T] (r c : P ⊕ Q → T) (Y : P × Q → Prop)

def triple (u : Tag P Q) : Triple := ⟨code (r (src u)),code (r (via u)),code (r (dst u))⟩
def pair (u : Tag P Q) : PairPath :=
  ⟨triple r u,triple c u,Y (left u),Y (right u)⟩

omit [Fintype P] [Fintype Q] [Nonempty P] in
lemma first (u : Tag P Q) : (pair r c Y u).first = bit (bad r c Y (left u)) := by
  cases u <;> simp only [pair,PairPath.first,bad,hit,src,via,left,triple,Sum.elim_inl,
    Sum.elim_inr,code_eq,eq_comm (a := r (.inr _)) (b := r (.inl _)),
    eq_comm (a := c (.inr _)) (b := c (.inl _))]
omit [Fintype P] [Fintype Q] [Nonempty P] in
lemma second (u : Tag P Q) : (pair r c Y u).second = bit (bad r c Y (right u)) := by
  cases u <;> simp only [pair,PairPath.second,bad,hit,dst,via,right,triple,Sum.elim_inl,
    Sum.elim_inr,code_eq,eq_comm (a := r (.inr _)) (b := r (.inl _)),
    eq_comm (a := c (.inr _)) (b := c (.inl _))]

lemma leftE (G : Graph P Q) (π : Partition Q) (f : P × Q → ℝ) :
    (lawT G π).E (fun u => f (left u)) = G.inc.E f := by
  simp only [lawT,left,Sum.elim_inl,Sum.elim_inr,Law.const]; ring
lemma rightE (G : Graph P Q) (π : Partition Q) (f : P × Q → ℝ) :
    (lawT G π).E (fun u => f (right u)) = G.inc.E f := by
  simp only [lawT,right,Sum.elim_inl,Sum.elim_inr]
  rw [avP G f,Layout.groupAverage π G f];ring

lemma score (h : Ready G p π) :
    -4*p.δ ≤ (lawT G π).E (fun u => (triple r u).score) := by
  let f := fun x => r (.inl x)
  let g := fun q => r (.inr q)
  have e : (lawT G π).E (fun u => (triple r u).score) = G.paths π f g Walk.pathScore := by
    have hh (u : Tag P Q) : (triple r u).score = Walk.pathScore (r (src u)) (r (via u)) (r (dst u)) := by
      rw [Triple.eqScore]
      simp only [triple,Walk.pathScore,eqScore,code_eq]
    simp only [hh,lawT,src,via,dst,Sum.elim_inl,Sum.elim_inr,Graph.paths,Law.scale,Law.add,f,g]
  rw [e]
  have nn : 0 ≤ G.squareGap π f g :=
    G.inc.nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [nn,(abs_le.mp (G.gridEstimate π f g h.good)).1]

def Z (G : Graph P Q) (π : Partition Q) :=
  (lawT G π).E fun u => bothHit r c (src u) (dst u)

lemma pairs (h : Ready G p π) (b : Expansion G p) (f : ℝ)
    (h1 : f ≤ G.inc.E (fun e => bit (Y e))) (h2 : f ≤ G.inc.E (fun e => bit (¬ Y e))) :
    Nonempty (Pairs p.H p.δ f (failure G r c Y) (Z r c G π)) := by
  obtain ⟨m⟩ := marking r c Y b f h1 h2
  have hz : (toMass (lawT G π)).E (fun u => (pair r c Y u).both) = Z r c G π := by
    simp only [pair,PairPath.both,triple,code_eq,toMass_E,Z,bothHit]
  rw [← hz]
  refine ⟨makePairs (toMass (lawT G π)) (pair r c Y) (toMass_unit _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ m⟩
  · simp_rw [first,toMass_E]
    exact leftE G π (fun e => bit (bad r c Y e))
  · simp_rw [second,toMass_E]
    exact rightE G π (fun e => bit (bad r c Y e))
  · rw [toMass_E]
    change firstD G Y ≤ 2*(lawT G π).E (fun u => opp Y (left u) (right u))
    simp only [lawT,left,right,Sum.elim_inl,Sum.elim_inr]
    nth_rw 1 [G.byCenter]
    have hn : 0 ≤ G.inc.E (fun e => (G.group π e).E (fun t => opp Y e (e.1,t))) :=
      G.inc.nonneg fun _ => Law.nonneg _ fun _ => bit_nn _
    unfold firstD;linarith only [hn]
  · rw [hz]
    simp only [Z,lawT,src,dst,Sum.elim_inl,Sum.elim_inr]
    nth_rw 1 [G.byCenter]
    have hn : 0 ≤ G.inc.E (fun e => (G.group π e).E (fun t => bothHit r c (.inr e.2) (.inr t))) :=
      G.inc.nonneg fun _ => Law.nonneg _ fun _ => bit_nn _
    unfold firstZ;linarith only [hn]
  · exact G.κ.nonneg fun _ => Law.nonneg _ fun _ => Law.nonneg _ fun _ => bit_nn _
  · rw [toMass_E]; exact score r h
  · rw [toMass_E]; exact score c h
end Edge

end RichCircles.Cuts.Arithmetic
end
