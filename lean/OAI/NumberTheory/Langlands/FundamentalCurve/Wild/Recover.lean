module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Data
import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Problem.Image
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure
import OAI.MeasureTheory.Langlands.SubgroupHaarComparison
import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Compare

/-!
# Identification of the recovered wild measure
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wild

open WeilDegree UpperRam _root_.MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

variable {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V]

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W]

namespace Problem

open MeasureTheory.Langlands

variable (p : Problem W V)

private lemma local_comp {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    {A B C S : Set W} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hS : ∀ x ∈ S, x⁻¹ ∈ S)
    (hab : S * A ⊆ B) (hbc : S * B ⊆ C)
    (hn : (p.step c : Set W) ⊆ S * (p.step d : Set W)) :
    p.stripe c d A ≤ ∫⁻ r in Ioc c d, subHaar (p.step r) C := by
  have h (r : ℝ) (hr : r ∈ Ioc c d) :
      subHaar (p.step d) B ≤ subHaar (p.step r) C := by
    have := prob_subHaar (p.compact_step r)
    simpa using (subHaar_compare (p.compact_step d) (subHaar (p.step r))
      (fun _ hx => map_mul_right_subHaar (p.anti_step hr.2 hx))
      ((ae_subHaar _).mono fun _ hx => hn (p.anti_step hr.1.le hx))
      hS hB hC hbc).2
  have := p.stripe_finite hc d
  refine (subHaar_compare (p.compact_step d) (p.stripe c d)
    (fun _ hx => p.stripe_right hc hcd hx)
    ((p.ae_stripe_step _ _).mono fun _ hx => hn hx) hS hA hB hab).1.trans ?_

  rw [p.stripe_mass hc, mul_comm, ← Real.volume_Ioc, ← setLIntegral_const]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono h)

private lemma comp {b : ℝ} (hb : 0 ≤ b) {A C : Set W} (hA : IsCompact A) (hC : IsOpen C)
    (hAC : A ⊆ C) :
    p.stripe 0 b A ≤ ∫⁻ r in Ioc 0 b, subHaar (p.step r) C := by
  obtain ⟨U,U',hU,-,hu,hu',h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1 : W))) hA (hC.preimage continuous_mul)
    (by rintro ⟨_,y⟩ ⟨rfl,hy⟩; exact show 1 * y ∈ C by simpa using hAC hy)
  obtain ⟨T,hT,ht,e⟩ := exists_open_nhds_one_split (hU.mem_nhds (hu rfl))
  let S := T ∩ Inv.inv ⁻¹' T
  have hs : IsOpen S := hT.inter (hT.preimage continuous_inv)
  have h1 : 1 ∈ S := ⟨ht,by simpa⟩
  have hm : S * (S * A) ⊆ C := by
    rw [← mul_assoc]
    rintro _ ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz,rfl⟩
    exact h (show (x*y,z) ∈ U ×ˢ U' from ⟨e x hx.1 y hy.1,hu' hz⟩)

  apply le_of_short hb (F := fun c d => p.stripe c d A)
    (G := fun c d => ∫⁻ r in Ioc c d, subHaar (p.step r) C)
  · exact fun hc _ _ => p.stripe_bound hc _ _
  · intro c d _ hcd hd
    have hj : Disjoint (Ioc c d) (Ioc d b) := disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
    rw [p.stripe_add hcd hd, ← Ioc_union_Ioc_eq_Ioc hcd hd,
      lintegral_union measurableSet_Ioc hj]
    exact ⟨rfl,rfl⟩
  intro d hd _
  obtain ⟨c,hc,hn⟩ := p.step_near hd (U := S * (p.step d : Set W))
    hs.mul_right (fun _ hx => ⟨_,h1,_,hx,one_mul _⟩)
  exact ⟨c,hc,p.local_comp (S := S) hc.1 hc.2 hA.measurableSet hs.mul_right.measurableSet
    hC.measurableSet (fun _ hx => ⟨hx.2,by simpa using hx.1⟩) subset_rfl hm hn⟩

lemma stripe_eq {b : ℝ} (hb : 0 ≤ b) {A : Set W} (hA : MeasurableSet A) :
    p.stripe 0 b A = ∫⁻ r in Ioc 0 b, subHaar (p.step r) A := by
  let := p.upper
  let ν := (volume.restrict (Ioc 0 b)).bind (fun r => subHaar (p.step r))
  have e {C : Set W} (hC : MeasurableSet C) :
      ν C = ∫⁻ r in Ioc 0 b, subHaar (p.step r) C :=
    Measure.bind_apply hC (measurable_subHaar_ram W).aemeasurable
  have em : ν univ = ENNReal.ofReal (b - 0) := by
    have := fun r => prob_subHaar (p.compact_step r)
    simp [e]
  have : IsFiniteMeasure ν := ⟨em ▸ ENNReal.ofReal_lt_top⟩
  have := p.stripe_finite le_rfl b
  suffices p.stripe 0 b = ν by rw [this,e hA]
  apply Measure.eq_of_le_of_measure_univ_eq
  · intro S
    rw [S.measure_eq_iInf_isOpen ν]
    refine le_iInf fun U => le_iInf₂ fun hSU hU => (measure_mono hSU).trans ?_
    rw [hU.measure_eq_iSup_isCompact,e hU.measurableSet]
    exact iSup_le fun _ => iSup₂_le fun hKU hK => p.comp hb hK hU hKU
  rw [p.stripe_mass le_rfl,em]

theorem output : letI := p.upper; Output p.π p.σ := by
  let := p.upper
  refine ⟨p.left_step,p.step_image,?_⟩
  ext A hA
  let ν := volume.withDensity (fun r => subHaar (p.step r) A)
  rw [p.stripe_max A hA, wildMeasure_apply _ hA, ← withDensity_apply _ measurableSet_Ioi]
  have hi : Ioi 0 = ⋃ n : ℕ, Ioc 0 (n : ℝ) := by
    ext r
    rw [mem_iUnion]
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact ⟨fun hr => ⟨n,hr,hn.le⟩,fun ⟨_,h⟩ => h.1⟩
  have hm : Monotone (fun n : ℕ => Ioc 0 (n : ℝ)) :=
    fun _ _ h => Ioc_subset_Ioc_right (Nat.cast_le.mpr h)
  change _ = ν (Ioi 0)
  rw [hi,hm.measure_iUnion]
  refine iSup_congr fun n => ?_
  rw [p.stripe_eq (Nat.cast_nonneg n) hA]
  exact (withDensity_apply _ measurableSet_Ioc).symm

end Problem

/-- Recovery of wild measure and ramification filtration. -/
public theorem recover {π : W →ₜ* V} {σ : Measure W} (m : Law π σ) (h : Rich V) :
    ∃ upper : UpperRam W, letI := upper; Output π σ :=
  let p : Problem W V := ⟨π,σ,m,h⟩
  ⟨p.upper,p.output⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
