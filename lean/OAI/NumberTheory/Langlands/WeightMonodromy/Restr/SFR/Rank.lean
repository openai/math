module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Surface
import OAI.NumberTheory.Langlands.BiproConcrete

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C : Ac} [Abel C] {ι : Type} [Fintype ι]

theorem range_desc {X : ι → C} {Z : C} (f : ∀ i, Mor (X i) Z) :
    (bipro.desc f).range = Finset.univ.sup fun i => (f i).range := by
  apply le_antisymm
  · refine Mor.range_le_iff.mpr fun x => ?_
    rw [bipro.desc_apply]
    exact Sb.sum_mem _ fun i hi =>
      (Finset.le_sup (f := fun j => (f j).range) hi) ⟨_, rfl⟩
  · exact Finset.sup_le fun i _ => by
      rw [← bipro.incl_desc f i]
      exact Mor.range_seq_le ..

variable {V A Y : Type} [Measured C]

theorem Surface.rank_eq (F : Surface C V A Y) (H a)
    (v : ι → V) (w : ι → ℝ) (J : ι → Band Y) (t : ι → ℝ) :
    F.rank H a v w J t =
      (len C).sb (Finset.univ.sup fun i => (F.test H a (v i) (w i) (J i) (t i)).range) := by
  rw [rank, Length.rk, range_desc]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
