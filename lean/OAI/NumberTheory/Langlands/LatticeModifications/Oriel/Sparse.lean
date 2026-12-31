module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI

/-! # Sparse high field of positive tests -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)


/-- One rank-one packet at each sufficiently high label (and
through one sightline and one valid receipt each) sees the record.
-/
def Sparse (c : Seal.Mode) (w : (x.scene U F m).seed.Obj) (y : ℚ)
    {B : (x.venue U c F m).C.Obj} (f : B ⟶ ((x.scene U F m).gen c).obj w) : Prop :=
  ∃ (Y : Mint (bare x U F m).studio.heart) (r : ℝ), Y.Good r ∧
    ∀ᶠ x₀ in atTop,
      ∃ p, (bare x U F m).test.label p = x₀ ∧ (bare x U F m).test.rank p = 1 ∧
        ∃ S l h d, Receipts.Valid U d ∧
          Same (((bare x U F m).studio.seen F.cone c Y p).map f ≫ mark U F m c Y S w p l h)
            (Y.up.map (cut t U F a m y h d).incl)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
