module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Reader

/-! # Checking compatibility laws at joint packets -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {J : Graph} (X : J.Rep C.Obj) {E : Ac.{0}}
    (s : ActionA C.triCat.ac A) (t : ActionA D.triCat.ac A)
    (u : ActionA E A)
    (F : AF C.triCat.ac D.triCat.ac)

structure Meter where
  app (x a) : IsoA (t (F (X.seat x)) a) (F (s (X.seat x) a))
  near (x a) : ∃ y, Nonempty (IsoA (X.seat y) (s (X.seat x) a))
  detect (xs : List J.Obj) {x y} (f g : Mor (F (X.seat x)) (F (X.seat y))) :
    (∀ r : Reader s t u F, (∀ z ∈ xs, ∀ a, r.Fits (app z a)) → r.i.map f = r.i.map g) → f = g

section
variable {B : Ac.{0}} {K : Type} (G : K → B)

def Bright (x : B) : Prop :=
  ∃ k, Nonempty (IsoA (G k) x)

variable {G} {x y : B}

lemma bright (k) : Bright G (G k) := ⟨k,⟨IsoA.refl _⟩⟩

lemma Bright.of (h : Bright G x) (i : IsoA x y) : Bright G y :=
  let ⟨k,⟨j⟩⟩ := h; ⟨k,⟨j.trans i⟩⟩

lemma detect_bright {L : Type} (i : L → AF B E) (p : L → Prop)
    (d : ∀ {a b} (f g : Mor (G a) (G b)),
      (∀ l, p l → (i l).map f = (i l).map g) → f = g)
    (h : Bright G x) (k : Bright G y) {f g : Mor x y}
    (e : ∀ l, p l → (i l).map f = (i l).map g) : f = g := by
  obtain ⟨_,⟨m⟩⟩ := h
  obtain ⟨_,⟨n⟩⟩ := k
  apply m.hom_isIso.cancel_left.mp
  apply n.inv_isIso.cancel_right.mp
  exact d _ _ fun l s => by rw [AF.map_seq,AF.map_seq,e l s,AF.map_seq,AF.map_seq]

end

namespace Meter
variable {X s t u F} (m : Meter X s t u F)

local notation "B" => Bright (fun x => F (X.seat x))

include m in
lemma left (x a) : B (F (s (X.seat x) a)) :=
  let ⟨y,⟨j⟩⟩ := m.near x a; ⟨y,⟨F.iso j⟩⟩

include m in
lemma right (x a) : B (t (F (X.seat x)) a) :=
  (m.left x a).of (m.app x a).symm

lemma check (xs : List J.Obj) {x y} (h : B x) (k : B y) {f g : Mor x y} :
    (∀ r : Reader s t u F, (∀ z ∈ xs, ∀ a, r.Fits (m.app z a)) → r.i.map f = r.i.map g) → f = g :=
  detect_bright Reader.i _ (m.detect xs) h k

def card : Card X s t F where
  app := m.app
  edge {x y} l a := m.check [x,y] (m.right ..) (m.left ..) fun r h =>
    r.natural (h x (by simp) _) (h y (by simp) _) _ _
  check w e x := {
    spectator := fun g => by
      rw [e,e,← F.map_aid]
      exact m.check [x] (m.right ..) (m.left ..) fun r h =>
        r.natural (h x (by simp) _) (h x (by simp) _) _ _
    unit := m.check [x] (m.right ..) (bright x) fun r h =>
      r.unit w (by rw [e]; exact h x (by simp) _)
    assoc := fun a b => by
      obtain ⟨y,⟨j⟩⟩ := m.near x a
      exact m.check [x,y] ((m.right ..).of (t.assoc _ a b).symm) (m.left ..) fun r h =>
        r.assoc w (fun c => by rw [e]; exact h x (by simp) _)
          (r.like w (by rw [e]; exact h y (by simp) _) j) }

end Meter
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
