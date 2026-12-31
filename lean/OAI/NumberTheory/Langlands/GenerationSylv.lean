module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.IsSylv.SylvRealize
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.RealizationRank
import OAI.NumberTheory.Langlands.GenerationGraph
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.DensityLength

/-!
Rank uniqueness and realization on generators.
-/

public section

namespace OAI.NumberTheory.Langlands

universe u
variable {C D : Ac.{u}}

theorem IsSylv.exists_abel [IsSylv.Realization.{u}] [HasRealizations.{u}]
    {r : {X Y : C} → Mor X Y → ℝ} (hr : IsSylv r) :
    ∃ (D : Ac.{u}) (_ : Abel D) (_ : Measured D) (i : AF C D),
      i.Generates ∧ ∀ ⦃X Y⦄ (f : Mor X Y), (len D).rk (i.map f) = r f := by
  obtain ⟨S,hs,he⟩ := hr.exists_rep
  obtain ⟨D,_,m,i,R,h⟩ := S.exists_measured_realization
  refine ⟨D,_,m,i,i.generates_iff_free.mpr ⟨R.dense,
    hs.of_injective R.inv (fun e => Function.LeftInverse.injective R.hom_inv e)⟩, ?_⟩
  intro X Y f
  rw [← he, ← i.ppLength_rank]
  unfold RawPP.Length.rank
  rw [← h.sb_cut]
  unfold RawPP.Realization.cut
  rw [R.hom.app_map, R.hom.app_top]
  rfl


theorem AF.Generates.eq_lengths [Abel D] {G : Type} [AddCommGroup G]
    [PartialOrder G] [IsOrderedAddMonoid G]
    {i : AF C D} (hi : i.Generates) {ℓ ℓ' : Length D G}
    (h : ∀ ⦃X Y⦄ (f : Mor X Y), ℓ.rk (i.map f) = ℓ'.rk (i.map f)) :
    ℓ = ℓ' := by
  apply hi.subquot.length_ext
  intro X p
  exact (i.ppLength ℓ').app_of_rank (i.ppLength ℓ) (.id _)
    (fun f => by rw [AF.ppLength_rank, AF.ppLength_rank]; exact h f)
    (.id _) ((i.generates_iff_free.mp hi).2 (X := X) p)

end OAI.NumberTheory.Langlands
