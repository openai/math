module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffCert
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Approximation of KZ integrals

Rectilinearize; search for a uniform approximation by a polynomial;
use exact monomial moments on the cube.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect.Approx

open Set Filter Topology

open Geo Effective MeasureTheory

variable {n : ℕ}

def model {k : ℕ} (d : Fin k → Fin n → ℕ) (c : Fin k → ℝ) (x : BoxSpace n) : ℝ :=
  ∑ j, c j * ∏ i, x i ^ d j i

def answer {k : ℕ} (d : Fin k → Fin n → ℕ) (c : Fin k → ℝ) : ℝ :=
  ∑ j, c j * ∏ i, ((d j i : ℝ) + 1)⁻¹

open MvPolynomial in
lemma approximation {f : BoxSpace n → ℝ} (hf : ContinuousOn f tile)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (d : Fin k → Fin n → ℕ) (c : Fin k → ℝ),
      ∀ x ∈ tile, |model d c x - f x| < ε := by
  let s := @tile n
  let Z (i : Fin n) : C(s, ℝ) := ⟨fun x => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let A := (aeval (R := ℝ) Z).range
  have hA : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i, hi⟩ : ∃ i, Z i x ≠ Z i y := by
      by_contra! H
      exact h (Subtype.ext (funext H))
    exact ⟨Z i, ⟨_, ⟨X i, aeval_X _ _⟩, rfl⟩, hi⟩
  let : CompactSpace s := isCompact_iff_compactSpace.mp compact_tile
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A hA _ hf.domRestrict ε he
  let e := (Fintype.equivFin p.support).symm
  refine ⟨_, fun j => (e j).1, fun j => coeff (e j) p, fun x hx => ?_⟩
  let h := ContinuousMap.evalAlgHom ℝ ℝ (⟨x, hx⟩ : s)
  suffices model (fun j => (e j).1) (fun j => coeff (e j) p) x = h (aeval Z p) by
    rw [this]
    exact hp ⟨x, hx⟩
  symm
  nth_rw 1 [p.as_sum]
  rw [← Finset.sum_attach, map_sum, map_sum]
  symm
  apply Fintype.sum_equiv e
  intro j
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), map_mul, map_prod,
    AlgHom.commutes, Algebra.algebraMap_self_apply]
  simp only [map_pow]
  rfl

lemma integrable_of_cont {f : BoxSpace n → ℝ} (hf : ContinuousOn f tile) :
    IntegrableOn f box :=
  (hf.integrableOn_compact compact_tile).mono_set box_tile

lemma model_integral {k : ℕ} (d : Fin k → Fin n → ℕ) (c : Fin k → ℝ) :
    ∫ x in box, model d c x = answer d c := by
  unfold answer model
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, volume_pi, box, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun i t => t ^ d j i)]
    simp_rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp
  · intro j _
    exact integrable_of_cont (by fun_prop)

variable [ESATheory]

theorem cube :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℝ,
      ALL _ : ContinuousOn f tile, approxR (∫ x in box, f x)) := by
  eff_intro' n f hf m
  let ε : ℝ := (2^m)⁻¹/2
  have he : 0 < ε := by unfold ε; positivity
  eff_obtain p hp : FIND p : Σ k, (Fin k → Fin n → ℕ) × ℚ,
      ∃ c : Fin p.1 → ℝ, (∀ x ∈ tile, |model p.2.1 c x - f x| < ε) ∧
        |answer p.2.1 c - p.2.2| < ε
  · eff_search
    · obtain ⟨k, d, c, hc⟩ := approximation hf he
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show answer d c - ε < answer d c + ε by linarith)
      exact ⟨⟨k, d, q⟩, c, hc, show |answer d c - q| < ε by rw [abs_lt]; constructor <;> linarith⟩
    · eff
    · eff_intro p
      eff_apply can_semi_of_decide
      eff_apply esa.decide
      unfold model answer ε
      esa_eff
  eff_use p.2.2
  · eff
  obtain ⟨c, hc, hq⟩ := hp
  have hb : volume (@box n) = 1 := by rw [volume_pi, box, Measure.pi_pi]; simp
  have hi : |answer p.2.1 c - ∫ x in box, f x| ≤ ε := by
    rw [← model_integral, ← integral_sub
      (integrable_of_cont (by unfold model; fun_prop)) (integrable_of_cont hf)]
    simpa [Measure.real, hb] using norm_setIntegral_le_of_norm_le_const
      (f := fun x => model p.2.1 c x - f x) (C := ε)
      (μ := volume) (s := box) (by rw [hb]; simp) (fun x hx => (hc x (box_tile hx)).le)
  rw [abs_le] at hi
  rw [abs_lt] at hq ⊢
  unfold ε at hq hi
  constructor <;> linarith

variable [PolyAPI]

theorem approx_integral :
    Can (INPUT n, SAINPUT f : BoxSpace n → ℝ, ALL _ : Integrable f, approxR (∫ x, f x)) := by
  eff_intro' n f hi
  eff_obtain k l h := cubes n f hi
  · eff
  · eff
  let g x := ∑ i, (l i).val x
  have hc : ContinuousOn g tile :=
    continuousOn_finsetSum _ (fun i _ => Leaf.cont (h.1 i))
  have he : (∫ x, f x) = ∫ x in box, g x := by
    rw [h.2]
    exact (integral_finsetSum _ (fun i _ => Leaf.integrable (h.1 i))).symm
  rw [he]
  eff_apply cube n g hc
  · eff
  · unfold g; esa_eff

theorem assemblyStep : KZApprox := by
  unfold KZApprox
  eff_intro z _
  eff_obtain n f h := kz.elim z
  · eff
  eff_split
  · rw [show z.re = ∫ x, (f x).re from by rw [← h.2]; exact (integral_re h.1).symm]
    eff_apply approx_integral n (fun x => (f x).re) h.1.re
    · eff
    · esa_eff
  · rw [show z.im = ∫ x, (f x).im from by rw [← h.2]; exact (integral_im h.1).symm]
    eff_apply approx_integral n (fun x => (f x).im) h.1.im
    · eff
    · esa_eff

end OAI.NumberTheory.Transcendence.Rect.Approx
