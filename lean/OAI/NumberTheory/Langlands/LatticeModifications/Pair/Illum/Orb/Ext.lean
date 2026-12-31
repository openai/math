module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails
public import OAI.NumberTheory.Langlands.DG.DGPlay
import OAI.NumberTheory.Langlands.Cuts.TExact.TExactCoh
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-! # Reading H⁰ along displayed metal -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Orb

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG
open scoped Ac

variable {E : Heart} (Y : Mint E) {M : Metal}

private def refund (y : Y.Tails) : AI (AF.id _) (Y.pay.seq Y.lift) := by
  rw [y.paid]
  exact y.equiv.equiv.counit.symm

public lemma read_diag (y : Y.Tails) {g : Y.metal.C ⟶ M.C} (m : M.Good)
    (e : Y.metal.price.Display M.price g.h) :
    ∃ (E' : Ac.{0}) (_ : Abel E') (_ : Measured E') (ext : AF E.C E')
      (H : AF M.C.triCat.ac E'), ext.Scales 1 ∧ M.price.Zeroth H ∧
        Nonempty (AI ((acFunctor g.h).seq H) (Y.H0.seq ext)) := by
  have t : Y.metal.price.TExact (-1/2) M.price.toCuts (-1/2) g.h :=
    ⟨e.exact, fun _ X => ⟨e.high X.1,e.low X.2⟩⟩
  let := m.integral.iMeasured
  refine ⟨M.heart, inferInstance, inferInstance, Y.lift.seq t.heart,
    M.price.coh (-1/2), ?_, m.integral.iMeasured_zeroth, ?_⟩
  · refine ⟨fun _ _ _ _ _ h => t.heart_exact (y.exact h), fun X => ?_, zero_le_one⟩
    rw [m.integral.iMeasured_length, ← y.mass]
    apply Complex.ofReal_injective
    rw [← m.integral.Z_iHeart, ← y.metal.integral.Z_iHeart]
    exact e.charge _
  · exact ⟨t.coh.symm.trans (((refund Y y).post t.heart).pre (Y.metal.price.coh (-1/2)))⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Orb

