module

public import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.Revenue
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Assembly aggregated across rows

Transfer of a mask table with ker constraints along scaled lenses when revenue matches.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Filter

universe u v
variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{max u v}]
  {P : ULPlan U C} [Measured P.cat]
  {M : Type*} [GeneralizedBooleanAlgebra M] {Ω : M}

/-- Assemble a sample of row assemblies. No requirement of uniformity
in the generation of rows; instead *revenue for the sampled kernels*
and *total length accounting* are required. -/
theorem Assembly.of_aggregate {V X : P.cat}
    {K : ∀ i, M → Sb (V.rep i)} {μ : M → ℝ} {ν : I → M → ℝ}
    {β : ∀ i, M → Mor (V.rep i) (X.rep i)}
    (good : ∀ᶠ i in U.f,
      Assembly Ω (K i) (ν i) (β i) ∧ Resolves (K i) ∧ LengthComplete (C i))
    (att : len _ X = μ Ω)
    (rev : Revenue (fun a => P.sub V (fun i => K i a)) μ) :
    Assembly Ω (fun a => P.sub V (fun i => K i a)) μ
      (fun a => P.map V X (fun i => β i a)) := by
  refine rev.assembly ⟨⟨?_, ?_⟩, ?_, ?_⟩ ?_ ?_ att
  · rw [← P.map_zero]
    exact P.map_congr_ae _ _ (good.mono fun _ h => h.1.add.bot)
  · intro a b hab
    rw [← P.map_add]
    exact P.map_congr_ae _ _ (good.mono fun _ h => h.1.add.add hab)
  · intro a; exact P.map_congr_ae _ _ (good.mono fun _ h => h.1.supp a)
  · intro a; rw [← P.sub_ker]; exact P.sub_mono_ae _ (good.mono fun _ h => h.1.kill a)
  · intro a ha
    rw [← P.sub_ker]; apply P.sub_mono_ae
    filter_upwards [good] with i ⟨g,s,_⟩
    exact (g.ker_eq s ha).le
  · intro a
    refine ⟨P.map X X (fun i => projector (β i) a), fun b => ?_⟩
    rw [← P.map_seq]; apply P.map_congr_ae
    filter_upwards [good] with i ⟨g,_,_⟩
    exact g.seq_projector a b

end OAI.NumberTheory.Langlands.LatticeModifications
