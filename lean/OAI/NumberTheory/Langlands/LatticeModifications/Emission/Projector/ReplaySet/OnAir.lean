module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.Screening
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.ReplaySet
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Audit

/-!
# Comparing sampled sales
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

open Lab

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D] {e : D → Prop}
variable {x : Lot K I} {y : Lot K J}
variable {L : Type} {W : UFrame L} {A B : L → Type} {π : ∀ i, A i → I} {ρ : ∀ i, B i → J}
variable {u : Lot.Footage x W π} {v : Lot.Footage y W ρ}
variable [Serre.Available.{0}] {b : x.U.Branch y.U} {P : Projector x y b}

variable {c : ∀ i, (u.row i).U.Branch (v.row i).U}
variable {Q : ∀ i, Projector (u.row i) (v.row i) (c i)} {o : L → Prop}

variable {ι : Type} {M : Lab ι} {m : Seal.Mode}
variable {X : Screen x e M} {Y : Screen y e M}
variable {R : ∀ i, Screen (u.row i) e M} {S : ∀ i, Screen (v.row i) e M}

lemma ReplaySet.balance (h : ReplaySet P Q o)
    {f g a b r} {s : L → ℝ} {t : ∀ i, ((R i).sec m).C ⟶ ((S i).sec m).C}
    (sale : P.Emits m X Y r f)
    (row : ∀ i, o i → (Q i).Emits m (R i) (S i) (s i) (t i))
    (left : u.Shows m X R a)
    (right : v.Shows m Y S b)
    (via : (u.listing m R).bup.Via (v.listing m S).bup id t g)
    (valid : (v.listing m S).bup.Valid)
    (thin : (v.listing m S).bup.Thin) :
    Nonempty ((((X.gen m).pre (u.toSeed e)).post (f ≫ b).h) ≅
      (((X.gen m).pre (u.toSeed e)).post (a ≫ g).h)) := by
  let j i z := (row i z).admits
  let ih := h.casts sale.admits j
  obtain ⟨k⟩ := (h.rehint (e := e) sale.admits j).carry valid thin
    (via.issues left.prints) right.prints
    (fun i z => (row i z).carries.some)
    (fun i => (u.gloss i _).post (t i).h) (fun i => v.gloss i _)
  rw [← u.core]
  exact ⟨Signal.Carry.compare (ih.full e)
    (ih.restrict (sale.post b))
    (k.left (((X.key m).pre (u.toCore e)).postIso (a.hComp g)))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
