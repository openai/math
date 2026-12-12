module

public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Strong weak Lefschetz slices (spec)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.WeakLefschetz

open Betti

/-- Through finitely many given rational points on a smooth
quasi-projective scheme of pure dimension d, a closed smooth
subscheme of prescribed dimension m such that relative cohomology
vanishes in degrees ≤ m. -/
def StrongSlice : Prop :=
  ∀ {K : Type} [Field K] [CharZero K]
    (X : SchFT K) [Smooth X.π] [IsQuasiProjective X.π]
    (d : ℕ) (_ : ∀ x, X.π.rdim x = d)
    {ι : Type} [Finite ι] (p : ι → (SFT.base (Sp K) ⟶ X))
    (m : ℕ), m ≤ d →
    ∃ (Y : SchFT K) (f : Y ⟶ X) (q : ι → (SFT.base (Sp K) ⟶ Y)),
      IsClosedImmersion f.hom ∧ (∀ i, q i ≫ f = p i) ∧
      Smooth Y.π ∧ (∀ y, Y.π.rdim y = m) ∧
      ∀ (s : K →+* ℂ) (i : ℤ), i ≤ m →
        Subsingleton (relCohom ℚ (f.an (Sp.pt s)) i)

end OAI.NumberTheory.Transcendence.WeakLefschetz
