module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.ObsBasic

/-! Single-wire versions of page transportation laws. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page

open CategoryTheory.Langlands

open scoped Ac
variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {E : Ledger S}
    {a : E.Page} {d : ℝ} {w u : NNReal} {p : Nat.Primes}
    {P : RankPP C} (σ : Obs S.toRankPP P)

theorem den_unit :
    P.map (tLUnit _).hom (σ.sp (a.den w (tUnit C))) = σ.sp (a.K w) := by
  rw [← σ.sp_map_iso, den, TensorPP.lcyl, ← S.toPP.map_seq, tBraid_tLUnit, S.ten.cyl_unit]

variable {σ}

theorem Travels.pre_K (t : a.Travels d σ.sp p) (h : a.Holds d)
    (hw : d ≤ w) (hu : w ≤ u) :
    P.pre (E.rad p w u) (σ.sp (a.K u)) = σ.sp (a.K w) := by
  rw [← den_unit σ, ← den_unit σ, P.toPP.map_hom, P.toPP.map_hom,
    ← P.toPP.pre_seq]
  rw [tLUnit_inv_nat, P.toPP.pre_seq, t.den_pre h hw hu]

theorem Travels.fills_K (t : a.Travels d σ.sp p) (h : a.Holds d)
    (hw : d ≤ w) (hu : w ≤ u) :
    σ.sp (a.K u) ⊔ P.map (E.rad p w u) ⊤ = ⊤ := by
  have e := congrArg (P.map (tLUnit _).hom) (t.fills h hw hu (tUnit C))
  rw [P.toPP.map_sup, den_unit σ, ← P.toPP.map_seq, tLUnit_nat,
    P.toPP.map_seq, P.toPP.map_hom_top, P.toPP.map_hom_top] at e
  rw [sup_comm]
  exact e

end OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page
