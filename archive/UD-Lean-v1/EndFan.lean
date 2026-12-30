module
public import EndChoose

@[expose] public section
noncomputable section
namespace RichCircles.Split
open Finset Cuts Walk Cuts.Arithmetic Filter
open scoped Classical
variable {P Q : Type} [Fintype P] [Fintype Q] [Nonempty P] {G : Graph P Q}

omit [Nonempty P] in
lemma fan (G : Graph P Q) (r : P) (s : Finset Q) (t : Finset P)
    (h : ∀ q ∈ s, G.edge r q ∧ ∃ x ∈ t, x ≠ r ∧ G.edge x q) :
    (s.card:ℝ) ≤ 2*t.card := by
  let B (x : P) := univ.filter (fun q => x ≠ r ∧ G.edge x q ∧ G.edge r q)
  have sub : s ⊆ t.biUnion B := by
    intro q hq
    obtain ⟨a,x,hx,n,e⟩ := h q hq
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,n,e,a⟩⟩
  have z (x : P) (_ : x ∈ t) : (B x).card ≤ 2 := by
    by_cases k : x=r
    · simp [B,k]
    · exact (card_le_card (show B x ⊆ univ.filter (fun q => G.edge x q ∧ G.edge r q)
        from fun q hq => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hq).2.2⟩)).trans (G.common x r k)
  rw [mul_comm]
  exact_mod_cast (card_le_card sub).trans (card_biUnion_le_card_mul t B 2 z)

omit [Fintype P] [Nonempty P] in
lemma other {s : Finset P} (r : P) (hs : 1 < s.card) : ∃ x ∈ s, x ≠ r := by
  obtain ⟨x,hx,y,hy,h⟩ := one_lt_card.mp hs
  by_cases k : x = r
  · exact ⟨y,hy,k ▸ Ne.symm h⟩
  · exact ⟨x,hx,k⟩

omit [Nonempty P] in
lemma upperPoint (G : Graph P Q) (hd : 2 ≤ G.dQ) (r : P) :
    G.dx r ≤ 2*(Fintype.card P:ℝ) := by
  rw [G.dx_card,←card_univ]
  apply fan G r
  intro q hq
  have u := hd.trans (G.lowQ q)
  have hn : 2 ≤ (univ.filter (fun x => G.edge x q)).card := by exact_mod_cast u
  obtain ⟨x,hx,he⟩ := other r hn
  exact ⟨(mem_filter.mp hq).2,x,mem_univ _,he,(mem_filter.mp hx).2⟩

def rich (B : P → Q → Prop) (q : Q) := 514 ≤ (univ.filter fun x => B x q).card
def branch (B : P → Q → Prop) (r : P) := univ.filter fun q => B r q ∧ rich B q
def columns (G : Graph P Q) (B : P → Q → Prop) :=
  univ.filter fun r => G.dP/4 ≤ ((branch B r).card:ℝ)
def mark (B : P → Q → Prop) (x r : P) := x ≠ r ∧ ∃ q, B x q ∧ B r q

structure Plane (G : Graph P Q) where
  z : P → ℂ
  w : P → ℂ
  u : Q → ℂ
  v : Q → ℂ
  iz : Function.Injective z
  iu : Function.Injective u
  eq : ∀ x q, G.edge x q → (z x-u q)*(w x-v q)=1
def Plane.atP (l : Plane G) (x : P) : XY := (l.z x,l.w x)

omit [Nonempty P] in
lemma spread (l : Plane G) (B : P → Q → Prop) (sub : ∀ x q, B x q → G.edge x q)
    (hp : 2048 ≤ G.dP) (r : P) (hr : r ∈ columns G B) :
    enough l.atP (mark B) (G.dP/16) r := by
  intro f d hn
  obtain ⟨g,ng,dg,e⟩ := avoidCurve d hn
  let s := (branch B r).filter (fun q => g.eval (l.u q) ≠ 0)
  have low : G.dP/8 ≤ (s.card:ℝ) := by
    let t := (branch B r).filter (fun q => ¬ g.eval (l.u q) ≠ 0)
    have sz := (zeroBound t l.u l.iu g ng (fun q hq => not_not.mp (mem_filter.mp hq).2)).trans dg
    have a : (s.card:ℝ) + t.card = (branch B r).card := by exact_mod_cast
      (card_filter_add_card_filter_not (s := branch B r) (fun q => g.eval (l.u q) ≠ 0))
    have b : (t.card:ℝ) ≤ 256 := by exact_mod_cast sz
    linarith only [a,b,(mem_filter.mp hr).2,hp]
  let T := univ.filter (fun x => mark B x r ∧ atPoint (l.atP x) f ≠ 0)
  suffices k : (s.card:ℝ) ≤ 2*(T.card:ℝ) by
    change _ ≤ (T.card:ℝ)
    linarith only [low,k]
  apply fan G r
  intro q hq
  obtain ⟨hb,hg⟩ := mem_filter.mp hq
  obtain ⟨br,rb⟩ := (mem_filter.mp hb).2
  obtain ⟨p,np,dp,t⟩ := e _ (l.v q) hg
  let D := univ.filter (fun x => B x q)
  let W := D.filter (fun x => atPoint (l.atP x) f ≠ 0)
  let Z := D.filter (fun x => ¬ atPoint (l.atP x) f ≠ 0)
  have z : Z.card ≤ 512 := by
    apply (zeroBound Z l.z l.iz p np ?_).trans dp
    intro x hx
    obtain ⟨hd,he⟩ := mem_filter.mp hx
    exact t _ _ (l.eq x q (sub _ _ (mem_filter.mp hd).2)) (not_not.mp he)
  have a : W.card+Z.card = D.card := card_filter_add_card_filter_not _
  change 514 ≤ D.card at rb
  obtain ⟨x,hx,ne⟩ := other r (show 1 < W.card by omega)
  obtain ⟨hd,he⟩ := mem_filter.mp hx
  have bx := (mem_filter.mp hd).2
  exact ⟨sub _ _ br,x,mem_filter.mpr ⟨mem_univ _,⟨ne,q,bx,br⟩,he⟩,ne,sub _ _ bx⟩

end RichCircles.Split
end
