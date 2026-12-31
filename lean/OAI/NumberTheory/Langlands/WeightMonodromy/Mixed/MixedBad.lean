module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Mixed.CompleteSpectra
public import OAI.NumberTheory.Langlands.FRep.Inertia
public import OAI.NumberTheory.Langlands.WD.Fss
import OAI.NumberTheory.Langlands.WeightMonodromy.Rebuild.PairDescent
import OAI.NumberTheory.Langlands.WD.SplitOps
import OAI.NumberTheory.Langlands.WD.Spectra
import OAI.NumberTheory.Langlands.WD.FssOps
import OAI.NumberTheory.Langlands.SameJordan
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.Jordan.Nullity

/-!
# Models of mixed pairs when spectra split
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mixed

open FRep

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {ι : AlgClosure ℚ →+* k}
  {E D : IntermediateField ℚ (AlgClosure ℚ)}

open WeilDegree

omit [TopologicalSpace W] [WeilDegree W] in
private lemma jordan {X : FRep k W} (ha : AllRoots ι E X) (g : W) :
    JordanOver ι E (X.ρ g) := by
  intro j hj
  have alg (x) (hx : x ∈ X.roots g) : IsAlgebraic ℚ x := by
    obtain ⟨_, _, rfl⟩ := ha g x hx
    exact isAlgebraic_emb ..
  apply SameJordan.of_nullity alg alg
  intro x n
  by_cases hx : x ∈ E
  · rw [hj x hx]
  have h₁ : ι x ∉ X.roots g := by
    rintro hm
    obtain ⟨y, hy, he⟩ := ha _ _ hm
    exact hx (ι.injective he ▸ hy)
  have h₂ : j x ∉ X.roots g := by
    rintro hm
    obtain ⟨y, hy, he⟩ := ha _ _ hm
    exact hx (j.injective ((hj y hy).trans he) ▸ hy)
  rw [Jordan.nullity_of_notMem _ _ h₁, Jordan.nullity_of_notMem _ _ h₂]

lemma extend_bad [IsAlgClosed k] (ι : AlgClosure ℚ →+* k)
    (E : IntermediateField ℚ (AlgClosure ℚ)) [FiniteDimensional ℚ E] (n : ℕ) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ), E ≤ D ∧ FiniteDimensional ℚ D ∧
      ∀ {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] {X : WD k W},
        AllRoots ι E X.r → X.r.inertiaIndex ≤ n → DefinedWD ι D X.fss := by
  obtain ⟨D, hED, hD, hδ⟩ := exists_uniform_delta E n
  refine ⟨D, hED, hD, ?_⟩
  intro W _ _ _ X ha hn
  have ht (i) : AllRoots ι E (X.fss.top i) := fun g x hx => ha g x (by
    rw [← X.roots_fss]; exact Multiset.mem_of_le (X.fss.roots_top_le _ _) hx)
  let := X.openKer.finite_inertia_quot
  exact Rebuild.pair_descend X.split_fss (fun i g _ => jordan (ht i) g) _
    (fun x h => ⟨⟨x, hED h⟩, rfl⟩) (QuotientGroup.mk' X.r.inertiaKer)
    (QuotientGroup.mk'_surjective _) (le_trans (QuotientGroup.ker_mk' _).le
      fun g hg => (X.ρ_fss_of_deg_zero g.property).trans hg)
    ((hδ _ hn).map ι)
