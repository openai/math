module

public import OAI.NumberTheory.Vojta.Geometry.Height.Normalizations
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilProperties
public import OAI.NumberTheory.Vojta.Geometry.Counting.TruncatedCount
import OAI.NumberTheory.Vojta.Geometry.Height.Center
import OAI.NumberTheory.Vojta.Geometry.Height.LinearSystems
import OAI.NumberTheory.Vojta.Geometry.Height.Model
import OAI.NumberTheory.Vojta.Geometry.Height.Formula
import OAI.NumberTheory.Vojta.Geometry.Counting.Truncation

/-! # Model heights and truncated counting -/

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.HermitianMetric
open NumberField

variable {X : Scheme.{0}} {L : X.Line}

/-- The archimedean norm used in the height formula depends only on the place w,
not on the choice of its embedding. -/
public lemma arch_norm {F : Type} [Field F] (H : HermitianMetric L)
    (x : X.pt F) (w : InfinitePlace F) (σ : F →+* ℂ) (hσ : InfinitePlace.mk σ = w)
    (a : F) :
    H.scale (x.map w.embedding) * ‖w.embedding a‖ = H.scale (x.map σ) * ‖σ a‖ := by
  replace hσ := hσ.trans w.mk_embedding.symm
  rcases InfinitePlace.mk_eq_iff.mp hσ with h | h
  · rw [h]
  rw [← h]
  change H.scale (x.map ((starRingEnd ℂ).comp σ)) * ‖star (σ a)‖ = _
  rw [← Scheme.pt.map_map, H.conj, norm_star]

/-- In particular, the continuity condition in HermitianMetric may equivalently
be checked separately over each complex embedding, on the relative analytic
space. -/
public lemma cont_iff {K : Type} [Field K] [NumberField K]
    (π : X ⟶ Sp K) {σ : (Sp K).pt ℂ} (x : π.An σ) (f : X.pt ℂ → ℝ) :
    ContinuousAt f x.1 ↔ ContinuousAt (fun y : π.An σ => f y.1) x := by
  have : Finite ((Sp K).pt ℂ) := Finite.of_equiv _ Sp.ptEquiv.symm
  have : T2Space ((Sp K).pt ℂ) := (Sp.isEmbedding_toRingHom K).t2Space
  have ho := (isOpen_discrete {σ}).preimage π.continuous_pt
  exact ho.isOpenEmbedding_subtypeVal.continuousAt_iff.symm

end OAI.NumberTheory.Vojta.Geometry.HermitianMetric

namespace OAI.NumberTheory.Vojta.Geometry

lemma archVariation {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} [IsProper π] {L : X.Line}
    (m : LineModel π L) (H : HermitianMetric L) : ArchVariation m H := by
  intro s hpos hs
  have := HermitianMetric.compact π
  have hc : Continuous (fun y => s y / H.scale y) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨u, hu⟩ := L.exists_frame' x.support
    have hn := Pi.isUnit_iff.mp u.isUnit x.support
    have ne (y : X.pt ℂ) : ‖y.eval u‖ ≠ 0 := norm_ne_zero_iff.mpr (u.isUnit.map _).ne_zero
    convert (hs hu hn).div (H.continuous hu hn) (mul_ne_zero (H.pos x).ne' (ne x)) using 1
    ext y
    exact (mul_div_mul_right _ _ (ne y)).symm
  obtain ⟨C, hC⟩ := (isCompact_range
    (hc.log (fun x => (div_pos (hpos x) (H.pos x)).ne')).abs).bddAbove
  refine ⟨C, ?_⟩
  intro F _ _ x a ha σ hσ
  have hp : 0 < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [cvHeight, ← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    ← Finset.sum_sub_distrib, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, mul_comm C, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have ne : ‖σ w a‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero _).mpr ha)
  rw [H.arch_norm x w _ (hσ w), ← mul_sub, abs_mul, Nat.abs_cast,
    ← Real.log_div (mul_ne_zero (hpos _).ne' ne) (mul_ne_zero (H.pos _).ne' ne),
    mul_div_mul_right _ _ ne]
  exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (Nat.cast_nonneg _)

public theorem cvHeights : CVHeights := by
  intro K _ _ X _ π _
  exact {
    model := fun L => ⟨(LineModel.exists_strict π L).choose⟩
    metric := HermitianMetric.exists_metric π
    hasOrder_iff := LineModel.hasOrder_iff
    finite := fun m => m.finite_ord centerSpec
    exactHeight := fun m => m.exactHeight centerSpec
    iff := fun m => m.isWeil_iff centerSpec
  }

public theorem heightSpec : HeightSpec where
  toCenterSpec := centerSpec
  finite_price m := m.finite_price
  one := IsWeil.one
  iso := IsWeil.iso
  mul := IsWeil.mul
  div := IsWeil.div
  pow := IsWeil.pow
  pull := IsWeil.pull
  exists_height π _ L := by
    have cv := cvHeights π
    obtain ⟨h, hh, _⟩ := cv.exactHeight (cv.model L).some (cv.metric L).some
    exact ⟨h, hh⟩
  lower π _ _ _ hh := hh.lower centerSpec π
  lower_big π _ _ _ hh := hh.lower_big centerSpec π
  eval_big π _ _ _ hh := hh.eval_big centerSpec π
  northcott π _ _ _ hh ha := hh.northcott centerSpec π ha

public theorem countSpec : CountSpec := countSpec_of_centers centerSpec

public theorem heightCertificate : HeightCertificate where
  cv := cvHeights
  count_certificate := countCertificate
  strict_model := LineModel.exists_strict
  arch_degree := Place.Infinity.finrank
  arch_norm := HermitianMetric.arch_norm
  cont_iff := HermitianMetric.cont_iff
  archVariation := archVariation
  extension M D _ _ _ x _ hw := ⟨M.extension x hw, M.contact_iff D x hw⟩
  finite_contact := countSpec.finite_contact
  change_count M N D hD := by
    obtain ⟨C, hC⟩ := countSpec.pull N M (𝟙 _) hD
    refine ⟨C, fun x hx => ?_⟩
    simpa using hC x hx

end OAI.NumberTheory.Vojta.Geometry
