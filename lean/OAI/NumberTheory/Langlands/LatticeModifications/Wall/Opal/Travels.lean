module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Gem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Gonfalon

/-!
# Deploying a change of precision

Restriction of `Model.Map.permission` to `Zoom`. Thus one can use
the deployed equivariance results of `../Model/Gonfalon`
on any model map of the indicated ramification, including in a `Gem`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open Polynomial

variable {R : Roster} {S : Shape R}

variable {A B : Ordnance S} {e : ℕ+}
  {O P : Layer S}

theorem Zoom.pairing (z : Zoom A B e)
    {M : Model O B.T} {Y : Model P A.T}
    (u : M.Map Y) (ram : u.layer.e = e) :
    Nonempty (u.Pairing B.N A.N) := by
  have h j :
      Precision.power ((X : R.k[X]) ^ e.val) (A.N j) = Precision.power X (amplify e A.N j) := by
    unfold amplify
    cases A.N j with
    | none => rfl
    | some n => exact (pow_mul _ _ _).symm
  refine u.permission e ram (fun j => ?_) (fun j => ?_)
  · rw [h j]
    exact z.fit j
  · rw [h j]
    exact z.precision j

theorem Gem.pairing (z : Zoom A B e) {X : A.Cell O} {Y : B.Cell O} (g : Gem e X Y) :
    Nonempty (g.m.Pairing B.N A.N) :=
  z.pairing _ g.ram

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
