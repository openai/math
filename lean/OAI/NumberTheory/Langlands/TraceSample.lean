module

public import OAI.NumberTheory.Langlands.SampleSet

/-!
# Sample set lemmas

Samples can be shrunk co-finitely. Intersection works too, but only if the sequence of
windows is the same.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology PNT

variable {F : Type} [Field F] [NumberField F]
variable {S T : Set (FinPlace F)} {t R : ℝ} {u : ℕ → ℝ}

open Classical in
/-- The missing degree-one places in a window. -/
noncomputable def missingWindow (S : Set (FinPlace F)) (t R : ℝ) : Finset (FinPlace F) :=
  ((ideals F).window (Set.Icc (t - R) (t + R))).filter fun v => v.q = v.p.val ∧ v ∉ S

lemma mem_missingWindow {v : FinPlace F} :
    v ∈ missingWindow S t R ↔
      Real.log v.q ∈ Set.Icc (t - R) (t + R) ∧ v.q = v.p.val ∧ v ∉ S := by
  classical
  rw [missingWindow, Finset.mem_filter, (ideals F).mem_window bddAbove_Icc]; rfl

lemma missingMass_eq_sum (S : Set (FinPlace F)) (t R : ℝ) :
    missingMass S t R = ∑ v ∈ missingWindow S t R, Real.log v.q / v.q := by
  simp [missingMass, Size.mass, missingWindow, Finset.sum_filter]

private lemma nonneg (v : FinPlace F) : 0 ≤ Real.log v.q / v.q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast v.one_lt_q.le)) (by positivity)

lemma missingMass_nonneg (S : Set (FinPlace F)) (t R : ℝ) : 0 ≤ missingMass S t R := by
  rw [missingMass_eq_sum]
  exact Finset.sum_nonneg fun _ _ => nonneg _

lemma missingMass_inter_le (S T : Set (FinPlace F)) (t R : ℝ) :
    missingMass (S ∩ T) t R ≤ missingMass S t R + missingMass T t R := by
  classical
  have eq : missingWindow (S ∩ T) t R = missingWindow S t R ∪ missingWindow T t R := by
    ext
    simp only [mem_missingWindow, Finset.mem_union, Set.mem_inter_iff]
    tauto
  simp only [missingMass_eq_sum, eq]
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => nonneg _)

lemma missingMass_anti (h : S ⊆ T) (t R : ℝ) :
    missingMass T t R ≤ missingMass S t R := by
  simp only [missingMass_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => nonneg _)
  intro v hv
  obtain ⟨hv, hd, ht⟩ := mem_missingWindow.mp hv
  exact mem_missingWindow.mpr ⟨hv, hd, fun hs => ht (h hs)⟩

lemma eventually_missingMass_zero (h : S ∈ degreeOne F) (R : ℝ) :
    ∀ᶠ t in atTop, missingMass S t R = 0 := by
  have hf : {v | ¬(v.q = v.p.val → v ∈ S)}.Finite := eventually_degreeOne_iff.mp h
  obtain ⟨B, hB⟩ := (hf.image (fun v => Real.log v.q)).bddAbove
  filter_upwards [eventually_gt_atTop (B + R)] with t ht
  rw [missingMass_eq_sum]
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨hw, hd, hs⟩ := mem_missingWindow.mp hv
  exact ((lt_sub_iff_add_lt.mpr ht).trans_le hw.1).not_ge (hB ⟨v, fun h => hs (h hd), rfl⟩) |>.elim

lemma eventually_missingMass_le (h : ∀ᶠ v in degreeOne F, v ∈ S → v ∈ T) (R : ℝ) :
    ∀ᶠ t in atTop, missingMass T t R ≤ missingMass S t R := by
  let U := {v | v ∈ S → v ∈ T}
  have sub : S ∩ U ⊆ T := fun _ hv => hv.2 hv.1
  filter_upwards [eventually_missingMass_zero (S := U) h R] with t ht
  simpa [ht] using (missingMass_anti sub t R).trans (missingMass_inter_le S U t R)

namespace SampleSet

open Langlands

lemma of_degreeOne (ht : Tendsto u atTop atTop) (hd : ∀ v ∈ S, v.q = v.p.val)
    (h : S ∈ degreeOne F) : SampleSet S u :=
  ⟨hd, ht, fun R _ => tendsto_const_nhds.congr'
    ((ht.eventually (eventually_missingMass_zero h R)).mono fun _ he => he.symm)⟩

lemma exists_of_degreeOne {P : FinPlace F → Prop} (ht : Tendsto u atTop atTop)
    (h : ∀ᶠ v in degreeOne F, P v) : ∃ S, SampleSet S u ∧ ∀ v ∈ S, P v :=
  ⟨{v | v.q = v.p.val ∧ P v},
    of_degreeOne ht (fun _ hv => hv.1) (eventually_degreeOne.and h), fun _ hv => hv.2⟩

lemma filter_le (h : SampleSet S u) : cofinite ⊓ 𝓟 S ≤ degreeOne F :=
  inf_le_inf_left _ (principal_mono.mpr h.degree)

lemma mono (h : SampleSet S u) (hd : ∀ v ∈ T, v.q = v.p.val)
    (hst : ∀ᶠ v in degreeOne F, v ∈ S → v ∈ T) : SampleSet T u :=
  ⟨hd, h.tendsto, fun R hR => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.missing R hR) (Eventually.of_forall fun _ => missingMass_nonneg ..)
    (h.tendsto.eventually (eventually_missingMass_le hst R))⟩

lemma inter (h : SampleSet S u) (h' : SampleSet T u) : SampleSet (S ∩ T) u := by
  refine ⟨fun v hv => h.degree v hv.1, h.tendsto, fun R hR => ?_⟩
  have hm := (h.missing R hR).add (h'.missing R hR)
  rw [add_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => missingMass_nonneg ..) (fun _ => missingMass_inter_le ..)

lemma inter_degreeOne (h : SampleSet S u) (h' : T ∈ degreeOne F) : SampleSet (S ∩ T) u := by
  apply h.mono (fun v hv => h.degree v hv.1)
  filter_upwards [h'] with _ ht hs using ⟨hs, ht⟩

lemma inter_cofinite (h : SampleSet S u) (h' : T ∈ cofinite) : SampleSet (S ∩ T) u :=
  h.inter_degreeOne (degreeOne_le_cofinite h')

lemma subset (h : SampleSet S u) (hs : T ⊆ S) (ht : T ∈ cofinite ⊓ 𝓟 S) : SampleSet T u :=
  h.mono (fun v hv => h.degree v (hs hv)) ((eventually_inf_principal.mp ht).degreeOne)

lemma shrink (h : SampleSet S u) {P : FinPlace F → Prop}
    (hp : ∀ᶠ v in cofinite ⊓ 𝓟 S, P v) : ∃ T ⊆ S, SampleSet T u ∧ ∀ v ∈ T, P v :=
  ⟨S ∩ {v | P v}, Set.inter_subset_left,
    h.subset Set.inter_subset_left (inter_mem (mem_inf_of_right (mem_principal_self S)) hp),
    fun _ hv => hv.2⟩

end SampleSet

end OAI.NumberTheory.Langlands
