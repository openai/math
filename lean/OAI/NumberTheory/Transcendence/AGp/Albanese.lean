module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper

/-!
# Albanese varieties and their quotients

`IsAlbanese` is the standard pointed universal property, in
particular defining the Jacobian of a pointed smooth projective
geometrically connected curve.

`AlbTheorem` gives existence in the generality we need, plus
a criterion identifying quotients by Betti cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp

open CategoryTheory AlgebraicGeometry Cell

section
variable {S : Scheme.{0}} {X : SFT S}

/-- The universal pointed map to an abelian variety (over the base). -/
structure IsAlbanese (x : SFT.base S ⟶ X) (J : AGp S) (j : X ⟶ J.alg) : Prop where
  av : J.AbVar
  pointed : x ≫ j = J.zeroHom
  factor {A : AGp S} (hA : A.AbVar) (f : X ⟶ A.alg) (hf : x ≫ f = A.zeroHom) :
    ∃! u : J ⟶ A, j ≫ u.alg = f

/-- Subtract a value to make a pointed map. -/
def center (A : AGp S) (x : SFT.base S ⟶ X) (f : X ⟶ A.alg) : X ⟶ A.alg :=
  SFT.pair f (X.toBase ≫ x ≫ f ≫ A.negHom) ≫ A.addHom

theorem run_center (A : AGp S) (x : SFT.base S ⟶ X) (f : X ⟶ A.alg)
    {R : Type} [CommRing R] {s : S.pt R} (z : X.pt s) :
    A.run (A.center x f) z = A.run f z - A.run f (x.pt (SFT.basePt s)) := by
  simp [center, sub_eq_add_neg, Subsingleton.elim (X.toBase.pt z) (SFT.basePt s)]
  rfl

theorem center_pointed (A : AGp S) (x : SFT.base S ⟶ X) (f : X ⟶ A.alg) :
    x ≫ A.center x f = A.zeroHom := by
  apply A.run_ext
  intro R _ s z
  rw [run_comp, run_center, Subsingleton.elim z (SFT.basePt s), sub_self, run_zeroHom]

theorem center_of_pointed {A : AGp S} {x : SFT.base S ⟶ X} {f : X ⟶ A.alg}
    (hf : x ≫ f = A.zeroHom) : A.center x f = f := by
  apply A.run_ext
  intro R _ s z
  rw [run_center, ← run_comp x, hf, run_zeroHom, sub_zero]

end

class AlbTheorem : Prop where
  existence {k : Type} [Field k] [CharZero k] (s : (Sp k).pt ℂ)
    {X : SFT (Sp k)} [Smooth X.π] [IsProjective X.π] [PathConnectedSpace (X.pt s)]
    (x : SFT.base _ ⟶ X) :
    ∃ (J : AGp (Sp k)) (j : X ⟶ J.alg), IsAlbanese x J j
  center_pull {S : Scheme.{0}} (s : S.pt ℂ) {X : SFT S} (x : SFT.base _ ⟶ X)
    {A : AGp S} (hA : A.AbVar) (f : X ⟶ A.alg) (R : Type) [Ring R] (i : ℤ) :
    pullB s R i (singleMap (A.center x f)) = pullB s R i (singleMap f)
  quotient {k : Type} [Field k] [CharZero k] (s : (Sp k).pt ℂ)
    {X : SFT (Sp k)} [Smooth X.π] [IsProjective X.π] [PathConnectedSpace (X.pt s)]
    {x : SFT.base _ ⟶ X} {J A : AGp (Sp k)} {j : X ⟶ J.alg}
    (hj : IsAlbanese x J j) (hA : A.AbVar) (f : X ⟶ A.alg) :
    ∃ u : J ⟶ A, j ≫ u.alg = A.center x f ∧
      (Surjective u.alg.hom ↔ Function.Injective (pullB s ℚ 1 (singleMap f)))

end OAI.NumberTheory.Transcendence.AGp
