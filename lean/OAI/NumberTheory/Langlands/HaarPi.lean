module

public import OAI.NumberTheory.Langlands.HaarBasic

/-!
# Finite products
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

-- As in Mathlib's integral_fintype_prod_eq_prod, reduce to splitting Fin.
private lemma lintegral_fin {n : ℕ} {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, Y i → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ y, ∏ i, f i (y i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let j := (0 : Fin (n + 1)).succAbove
    let F (y : ∀ i, Y (j i)) := ∏ i, f (j i) (y i)
    have m : Measurable F :=
      Finset.measurable_prod _ fun i _ ↦ (hf _).comp (measurable_pi_apply i)
    have h := (measurePreserving_piFinSuccAbove μ 0).lintegral_comp
      (f := fun p ↦ f 0 p.1 * F p.2)
      (((hf 0).comp measurable_fst).mul (m.comp measurable_snd))
    simp_rw [Fin.prod_univ_succAbove _ 0]
    exact h.trans ((lintegral_prod_mul (hf 0).aemeasurable m.aemeasurable).trans
      (congrArg _ (ih (fun i ↦ μ (j i)) (fun i ↦ hf (j i)))))

lemma lintegral_pi (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, X i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let j := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft X j
  have eval (y : ∀ i, X (j i)) i : e y (j i) = y i :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  rw [← (measurePreserving_piCongrLeft μ j).lintegral_comp_emb e.measurableEmbedding]
  change ∫⁻ y, ∏ i, f i (e y i) ∂_ = _
  simp_rw [← j.prod_comp, eval]
  exact lintegral_fin _ (fun _ ↦ hf _)

lemma pi_smul (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (c : ι → ℝ≥0) :
    (Measure.pi fun i ↦ c i • μ i) = (∏ i, c i) • Measure.pi μ := by
  apply pi_eq
  intro s hs
  simp only [Measure.smul_apply, pi_pi, ENNReal.smul_def, smul_eq_mul,
    ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]

lemma pi_eq_of_test {μ : ∀ i, Measure (X i)} [∀ i, SigmaFinite (μ i)]
    {ν : Measure (∀ i, X i)}
    (h : ∀ f : ∀ i, X i → ℝ≥0∞, (∀ i, Measurable (f i)) →
      ∫⁻ x, ∏ i, f i (x i) ∂ν = ∏ i, ∫⁻ x, f i x ∂μ i) :
    ν = Measure.pi μ := by
  classical
  symm
  apply pi_eq
  intro s hs
  have m := MeasurableSet.univ_pi hs
  let f i := (s i).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have e (x : ∀ i, X i) :
      ∏ i, f i (x i) = (Set.univ.pi s).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    simp [f, Set.indicator, Finset.prod_boole, Set.mem_pi]
  specialize h f (fun i ↦ measurable_const.indicator (hs i))
  simp_rw [e, lintegral_indicator m] at h
  simpa [f, lintegral_indicator (hs _)] using h

lemma preserving_pi_prod {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (fun p i ↦ (p.1 i, p.2 i)) ((Measure.pi μ).prod (Measure.pi ν))
      (Measure.pi fun i ↦ (μ i).prod (ν i)) := by
  have mt : Measurable fun p : (∀ i, X i) × (∀ i, Y i) ↦ fun i ↦ (p.1 i, p.2 i) :=
    Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨mt, pi_eq_of_test ?_⟩
  intro f hf
  have m : Measurable fun z : ∀ i, X i × Y i ↦ ∏ i, f i (z i) :=
    Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  let g i x := ∫⁻ y, f i (x, y) ∂ν i
  have hg i : Measurable (g i) := Measurable.lintegral_prod_right (hf i)
  rw [lintegral_map m mt, lintegral_prod]
  · calc
      _ = ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ := by
        apply lintegral_congr
        intro x
        exact lintegral_pi ν (f := fun i y ↦ f i (x i, y))
          (fun i ↦ (hf i).comp (measurable_const.prodMk measurable_id'))
      _ = _ := by
        rw [lintegral_pi _ hg]
        exact Finset.prod_congr rfl fun i _ ↦ (lintegral_prod _ (hf i).aemeasurable).symm
  · exact (m.comp mt).aemeasurable

variable {G : ι → Type*} [∀ i, Group (G i)]

lemma IsQHaar.pi {H : ι → Type*} [∀ i, Group (H i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableMul₂ (G i)] [∀ i, MeasurableSpace (H i)]
    {j : ∀ i, H i →* G i} {dg ν : ∀ i, Measure (G i)} {dh : ∀ i, Measure (H i)}
    [∀ i, SigmaFinite (dg i)] [∀ i, SigmaFinite (dh i)] [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, IsQHaar (j i) (dh i) (dg i) (ν i)) (hj : ∀ i, Measurable (j i)) :
    IsQHaar (MonoidHom.piMap j) (Measure.pi dh) (Measure.pi dg) (Measure.pi ν) := by
  have hp : MeasurePreserving (fun p ↦ (MonoidHom.piMap j) p.2 * p.1)
      ((Measure.pi ν).prod (Measure.pi dh)) (Measure.pi dg) :=
    (measurePreserving_pi _ _ (fun i ↦ (h i).preserving (hj i))).comp
      (preserving_pi_prod ν dh)
  constructor
  intro f hf
  rw [← hp.lintegral_comp hf, lintegral_prod]
  exact (hf.comp hp.measurable).aemeasurable

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, T2Space (G i)]

lemma modularCharacter_pi (g : ∀ i, G i) :
    modularCharacter g = ∏ i, modularCharacter (g i) := by
  let : ∀ i, MeasurableSpace (G i) := fun i ↦ borel _
  have : ∀ i, BorelSpace (G i) := fun i ↦ ⟨rfl⟩
  let μ : ∀ i, Measure (G i) := fun _ ↦ haar
  have h i : MeasurePreserving (· * g i) (μ i) (modularCharacter (g i) • μ i) :=
    ⟨measurable_id'.mul_const _, map_mul_right _⟩
  apply modularCharacter_eq_of_map (Measure.pi μ)
  rw [← pi_smul]
  exact (measurePreserving_pi _ _ h).map_eq

instance [∀ i, Unimodular (G i)] : Unimodular (∀ i, G i) where
  mod_eq_one g := by simp [modularCharacter_pi]

end OAI.NumberTheory.Langlands
