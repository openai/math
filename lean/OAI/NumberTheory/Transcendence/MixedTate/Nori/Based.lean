module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

/-! # Maps of pairs to a pointed scheme

Wrapper to talk about `H₁` of the induced map, even when the bases differ.
Primarily, a constant pair over qbar, mapped to a target scheme over ℂ.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Betti

variable {S : Scheme.{0}} {D X : SchFT qbar} {Y : SFT S}

/-- Continuous map of pairs on complex fibers, with target a pointed scheme. -/
structure Based (d : D ⟶ X) (p : SFT.base S ⟶ Y) (s : S.pt ℂ) where
  map : C(X.pt qfiber, Y.pt s)
  based (x : D.pt qfiber) : map (d.pt x) = p.pt (SFT.basePt s)

/-- Relative rational homology. -/
abbrev H1 {Y : SFT S} {E : SFT S} (p : E ⟶ Y) (s : S.pt ℂ) :=
  Module.Dual ℚ (relCohom ℚ (p.an s) 1)

namespace Based

variable {d : D ⟶ X} {p : SFT.base S ⟶ Y} {s : S.pt ℂ} (f : Based d p s)

def pull : relCohom ℚ (p.an s) 1 →ₗ[ℚ] relCohom ℚ (d.an qfiber) 1 :=
  relPullH ℚ _ _ f.map (.const _ (SFT.basePt s)) (ContinuousMap.ext f.based) 1

def push : H1 d qfiber →ₗ[ℚ] H1 p s := f.pull.dualMap


/-- Over the base qbar. -/
def ofMor {Y : SchFT qbar} (d : D ⟶ X) (p : SFT.base (Sp qbar) ⟶ Y)
    (m : X ⟶ Y) (w : d ≫ m = D.toBase ≫ p) : Based d p qfiber where
  map := m.an qfiber
  based x := by
    change (d ≫ m).pt x = _
    rw [w]
    exact congrArg p.pt (SFT.basePt_unique (D.toBase.pt x))

end Based

abbrev cfiber : (Sp ℂ).pt ℂ := Sp.pt (.id ℂ)
abbrev cq : Sp ℂ ⟶ Sp qbar := Sp.map (algebraMap qbar ℂ)

lemma cq_cfiber : cq.pt cfiber = qfiber := by simp [cq, cfiber, qfiber]

/-- The map comes from a scheme morphism after scalar extension to ℂ.
No algebraic compatibility with d is demanded (automatic by reducedness
in applications). -/
def Based.IsAlg {Y : SchFT ℂ} {d : D ⟶ X} {p : SFT.base (Sp ℂ) ⟶ Y}
    (f : Based d p cfiber) : Prop :=
  ∃ m : X.baseChange cq ⟶ Y, ∀ x, f.map ((X.cart cq).ptEquiv' cq_cfiber x) = m.pt x

end OAI.NumberTheory.Transcendence.MixedTate
