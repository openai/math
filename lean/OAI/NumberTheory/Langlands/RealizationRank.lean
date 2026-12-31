module

public import Mathlib.Topology.MetricSpace.Isometry

public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.DensityLength
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityLengthExtend
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityComplete
import OAI.NumberTheory.Langlands.PPLengthBasic

/-!
# Realizing a ranked system in a measured abelian category

Use a realization of the unranked PP system, then extend length
from the generating wires to the ambient category.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u

variable {C D : Ac.{u}} [Abel D] {S : RankPP C} {F : AF C D}

namespace RawPP.Realization

/-- Preserves lengths. -/
def Isometric [Measured D] (R : S.Realization F) : Prop :=
  ∀ {X} (p : S.pred X), (len D).sb (R.cut p) = S.len p

namespace Isometric

variable [Measured D] {R : S.Realization F} (h : R.Isometric) {X : C}

include h

theorem sb_cut (p : S.pred X) : (len D).sb (R.cut p) = S.len p := h p

theorem rk_cut (p : S.pred X) : rk (R.cut p) = rk p := h p

theorem len_read (q : Sb (F X)) : S.len (R.read q) = (len D).sb q := by
  rw [← h _, cut_read]

theorem rk_read (q : Sb (F X)) : rk (R.read q) = rk q := h.len_read q

theorem isometry_cut : Isometry (R.cut (X := X)) := by
  apply Isometry.of_dist_eq
  intro p q
  rw [Sb.dist_eq, S.dist_eq, Length.sbDist, ← cut_sup, ← cut_inf, h _, h _]
  rfl

theorem isometry_read : Isometry (R.read (X := X)) := by
  intro p q
  rw [← h.isometry_cut.edist_eq, cut_read, cut_read]

theorem lengthComplete [S.Complete] : LengthComplete D := by
  apply R.dense.lengthComplete
  intro X
  let e : S.pred X ≃ᵢ Sb (F X) := ⟨(R.cutIso X).toEquiv, h.isometry_cut⟩
  exact e.completeSpace_iff.mp inferInstance

end Isometric

/-- Extend the length of S to D along a realization. -/
theorem measured (R : S.Realization F) : ∃ _ : Measured D, R.Isometric := by
  let L := S.len.comp R.inv
  obtain ⟨ℓ,he⟩ := R.dense.exists_length L (fun X _ _ h =>
    rk_mono ((R.cutIso X).symm.monotone h))
  have h : ℓ.Faithful := R.dense.length_faithful (fun X p q hp => by
    rw [he, he]
    exact S.strict ((R.cutIso X).symm.strictMono hp))
  refine ⟨⟨ℓ,h⟩, ?_⟩
  intro X p
  calc
    ℓ.sb _ = S.len (R.read (R.cut p)) := he _
    _ = _ := by rw [read_cut]

end RawPP.Realization

theorem RankPP.exists_measured_realization [HasRealizations.{u}] (S : RankPP C) :
    ∃ (D : Ac.{u}) (_ : Abel D) (_ : Measured D) (F : AF C D) (R : S.Realization F),
      R.Isometric := by
  obtain ⟨D, _, F, ⟨R⟩⟩ := S.toPP.exists_realization
  obtain ⟨_, h⟩ := R.measured
  exact ⟨D, _, _, F, R, h⟩

end OAI.NumberTheory.Langlands
