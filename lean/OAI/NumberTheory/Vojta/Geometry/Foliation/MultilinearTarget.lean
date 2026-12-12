module

public import OAI.NumberTheory.Vojta.Geometry.Slope.MultilinearForms
import OAI.NumberTheory.Vojta.Geometry.Slope.Admissibility
import OAI.NumberTheory.Vojta.Geometry.Foliation.Wronskian

/-!
# The multilinear slope inequality with arbitrary target

Reduces to the scalar case by taking determinants.
-/

namespace OAI.NumberTheory.Vojta.Geometry
open MeasureTheory Module

variable {K : Type} [Field K] [CharZero K] {V : Type} [MeasurableSpace V]
  {G : GloballyValuedField K V} {ι : Type} [Fintype ι]
  {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [∀ i, FiniteDimensional K (E i)]
  {F : Type} [AddCommGroup F] [Module K F] [FiniteDimensional K F]


public lemma SlopeInequality.spanning
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    (t : MultilinearMap K E F) (ht : Submodule.span K (Set.range t) = ⊤)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    finrank K F * ((∑ i, r i) - ∫ v, c v ∂G.μ) ≤ n.deg := by
  let b := finBasis K F
  let d := finrank K F
  let t' := b.det.toMultilinearMap.compMultilinearMap (N := fun _ ↦ E) (fun _ ↦ t)
  have t'ne : t' ≠ 0 := by
    obtain ⟨y, hy, hy'⟩ := Foliation.exists_on_generators b.det.toMultilinearMap
      (fun _ ↦ Set.range t) b (by simp [ht])
      (by change b.det b ≠ 0; rw [b.det_self]; exact one_ne_zero)
    choose x hx using hy
    rw [← funext hx] at hy'
    intro e
    exact hy' (show t' (fun i ↦ x i.1 i.2) = 0 from by rw [e]; rfl)

  have bound : ∀ᵐ v ∂G.μ, ∀ x, G.abs v (t' x) ≤
      Real.exp (d * c v - Real.log ((n v).det b)) * ∏ i, m i.2 v (x i) := by
    filter_upwards [hc', hn.ae_det_pos b] with v hv pos
    intro x
    rw [Real.exp_sub, Real.exp_log pos, div_mul_eq_mul_div, le_div_iff₀ pos]
    let y j i := x ⟨j, i⟩
    change G.abs v (b.det (t ∘ y)) * _ ≤ _
    rw [← UltrametricSeminorm.det_eq]
    calc
      _ ≤ ∏ j, n v (t (y j)) := UltrametricSeminorm.det_le_prod _ _
      _ ≤ ∏ j, Real.exp (c v) * ∏ i, m i v (y j i) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (n v).nonneg _) (fun j _ ↦ hv _)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Fintype.prod_sigma]
        simp [d, y, Real.exp_nat_mul]
  have h := hs (E := fun i : (Σ _ : Fin d, ι) ↦ E i.2)
    (fun i ↦ m i.2) (fun i ↦ hm _) _ (fun i ↦ hr _) t' t'ne _
    ((hc.const_mul _).sub (hn.integrable_det b)) bound
  simp only [Pi.sub_apply] at h
  rw [Fintype.sum_sigma, integral_sub (hc.const_mul _) (hn.integrable_det b), integral_const_mul]
    at h
  simp [d] at h
  rw [hn.deg_eq b]
  linarith

public lemma SlopeInequality.target
    (hs : SlopeInequality)
    {m : ∀ i, AdelicMetric G (E i)} (hm : ∀ i, (m i).Good)
    {r : ι → ℝ} (hr : ∀ i, (m i).MinGE (r i))
    {n : AdelicMetric G F} (hn : n.Good)
    {s : ℝ} (hs' : n.MaxLE s)
    (t : MultilinearMap K E F) (ht : t ≠ 0)
    (c : V → ℝ) (hc : Integrable c G.μ)
    (hc' : ∀ᵐ v ∂G.μ, ∀ x, n v (t x) ≤ Real.exp (c v) * ∏ i, m i v (x i)) :
    (∑ i, r i) - (∫ v, c v ∂G.μ) ≤ s := by
  let S := Submodule.span K (Set.range t)
  let t' := t.codRestrict S (fun x ↦ Submodule.subset_span ⟨x, rfl⟩)
  have span : Submodule.span K (Set.range t') = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  have h := hs.spanning hm hr (hn.sub S) t' span c hc hc'
  have hS : 0 < finrank K S := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro bad
    apply ht
    ext x
    exact Submodule.mem_bot K |>.mp (bad ▸ (t' x).property)
  exact le_of_mul_le_mul_left (a := (finrank K S : ℝ)) (h.trans ((hs' S).trans_eq (mul_comm ..)))
    (by exact_mod_cast hS)

end OAI.NumberTheory.Vojta.Geometry
