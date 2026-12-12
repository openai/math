module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Marked
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Ambient pairs in the affine reduction (spec)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open PairVertex

variable {K : Type} [Field K]

/-- Property holds for vertices on a smooth affine, with connected complement. -/
def OnAmbient (s : K →+* ℂ) (P : PairVertex K → Prop) : Prop :=
  ∀ V, Smooth V.X.π → IsAffine V.X.X → IsConnected (Set.range (V.i.an (Sp.pt s)))ᶜ → P V

/-- First reduction via graph and excision. -/
def AmbientReduction : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] {s : K →+* ℂ} {F : Type} [Field F]
    {st : Stabilization s F} {P : PairVertex K → Prop},
    Propagates st P → OnAmbient s P → ∀ V, P V

/-- Weak form of Jouanolou's trick; in topology we need just a continuous
section, with connectedness also preserved. -/
def WeakJouanolou : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ) (X : SchFT K)
    [IsQuasiProjective X.π] [PathConnectedSpace (X.pt (Sp.pt s))],
    ∃ (A : SchFT K) (p : A ⟶ X) (σ : C(X.pt (Sp.pt s), A.pt (Sp.pt s))),
      Smooth p.hom ∧ IsAffine A.X ∧ PathConnectedSpace (A.pt (Sp.pt s)) ∧
      ∀ x, p.an (Sp.pt s) (σ x) = x

end OAI.NumberTheory.Transcendence.TopAffine
