module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.ThreadReel
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Threadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Rehint

/-!
# Projectors replaying on sampled lots
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable {L : Type} {W : UFrame L} {A B : L → Type} {π : ∀ i, A i → I} {ρ : ∀ i, B i → J}
variable {u : Lot.Footage x W π} {v : Lot.Footage y W ρ}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

variable {c : ∀ i, (u.row i).U.Branch (v.row i).U}
variable {Q : ∀ i, Projector (u.row i) (v.row i) (c i)} {o : L → Prop}

/-- Fiber-wise replay of sales. -/
structure ReplaySet (P : Projector x y b)
    (Q : ∀ i, Projector (u.row i) (v.row i) (c i))
    (o : L → Prop) : Prop where
  good : ∀ᶠ i in W.f, o i
  left : u.clips.Valid
  right : v.clips.Valid
  base (i) : o i → b.base ∘ ρ i = π i ∘ (c i).base
  sale {a d} (f : x.Arrow a d) (s : P.Sale f) :
    ∀ᶠ i in W.f, o i → ∀ r r' l m n,
      ∃ t : (Q i).Sale (c := a.retake (π i) r) (d := d.retake (π i) r')
          ⟨f.shoot.retake (π i) r r',l⟩,
        HEq (show (v.row i).Arrow ((rep b.base a).retake (ρ i) r)
          ((rep b.base a).retake (ρ i) r) from ⟨s.den.shoot.retake (ρ i) r r,m⟩) t.den ∧
        HEq (show (v.row i).Arrow ((rep b.base a).retake (ρ i) r)
          ((rep b.base d).retake (ρ i) r') from ⟨s.num.shoot.retake (ρ i) r r',n⟩) t.num

variable (ad : P.Admits) (row : ∀ i, o i → (Q i).Admits)

namespace ReplaySet

variable (h : ReplaySet P Q o)
include h

lemma rep_eq (i) (z : o i) (a : u.Thread) :
    (rep b.base a.seed.val).retake (ρ i) (a.width i) =
      rep (c i).base (a.seed.val.retake (π i) (a.width i)) :=
  congrArg (fun f => a.seed.val.retake f (a.width i)) (h.base i z)

include row in
lemma casts : Threadcast ad u v := by
  constructor
  intro a
  filter_upwards [h.good,a.eligible] with i z ha
  change (v.row i).hedge.Grown ((v.row i).grain
    ((rep b.base a.seed.val).retake (ρ i) (a.width i)))
  rw [h.rep_eq i z a]
  exact (row i z).grown ((u.rowDap i).obj a ha)

lemma obj (i z) (a : u.Thread) (p q) :
    (v.rowDap i).obj ((h.casts ad row).image a) p =
      (row i z).image ((u.rowDap i).obj a q) :=
  Subtype.ext (h.rep_eq i z a)

omit h [Serre.Available] in
private lemma horizontal {G H : Graph} {x y x' y' : G.Obj}
    (hx : x = x') (hy : y = y') {w : G.edge x y} {w' : G.edge x' y'}
    (e : HEq w w') (u : H.Obj) :
    HEq (Graph.BoxEdge.horizontal (H := H) w u) (Graph.BoxEdge.horizontal (H := H) w' u) := by
  subst x' y'
  rw [eq_of_heq e]

omit h [Serre.Available] in
private lemma some_heq {α β : Type} {a : α} {b : β} (e : HEq a b) : HEq (some a) (some b) := by
  cases e
  rfl

theorem rehint :
    Signal.Rehint W o ((h.casts ad row).signal e)
      (u.seedDap e) (v.seedDap e) (fun i z => (row i z).signal e) := by
  refine ⟨h.good,u.total h.left,v.total h.right,
    fun i z a p q => congrArg (fun b => (b,a.2)) (h.obj ad row i z a.1 q p), ?_⟩
  intro a d f s
  cases f with
  | @horizontal a d f b =>
    filter_upwards [h.sale (a := a.seed.val) (d := d.seed.val) f s] with i hi z l m n p q r t
    obtain ⟨j,k,g⟩ := hi z (a.width i) (d.width i) l m n
    have aa := h.obj ad row i z a r p
    have dd := h.obj ad row i z d t q
    exact ⟨j,some_heq (horizontal aa aa k (H := relief e) b),
      horizontal aa dd g (H := relief e) b⟩
  | @vertical a r t f =>
    refine .of_forall fun i z _ _ _ p _ q _ => ⟨(),?_,?_⟩
    · let A := (h.casts ad row).image a
      change HEq (none (α := ((v.row i).core.seeds e).edge
          ((v.rowDap i).obj A q, r) ((v.rowDap i).obj A q, r))) _
      unfold A
      rw [h.obj ad row i z a q p]
      rfl
    · let A := (h.casts ad row).image a
      change HEq (Graph.BoxEdge.vertical (G := (v.row i).core.graph) ((v.rowDap i).obj A q) f) _
      unfold A
      rw [h.obj ad row i z a q p]
      rfl

end ReplaySet
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
