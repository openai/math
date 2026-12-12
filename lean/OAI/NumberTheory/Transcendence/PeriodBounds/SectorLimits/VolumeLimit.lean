module

import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ArchimedeanBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits.ModelConvergence
import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Volume
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.EmbeddingLaws

/-!
## Passage to volumes

The moving-hub prices (after hub-price subtraction) decrease to
volumes. Pass the cap estimate through this decreasing limit.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open scoped Classical

open ExactCosts EmbeddingLaw Arith MeasureTheory Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open scoped ProbabilityTheory
attribute [local instance] Arith.primes_fact

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {S : Set RPlace}

attribute [local instance] marg_prob

section

variable {X : Type} {m : PortLayout} {T : Matrix X m.port K}
  {s : X × m.port → ℝ}

private lemma score (hs : ScorePair m s) (p : Plane) :
    IsScore (m.scene p X) s := by
  obtain ⟨r,a,ha,he⟩ := hs
  rw [show s = (fun z => r z.1 + a z.2) from funext (fun (i,j) => he i j)]
  exact ((IsScore.atom p r).pull (Layout.local_fst _ _)).add (m.score_scene ha p X)

private def scale (t : PositiveTemperature) (s : X × m.port → ℝ) (x : X × m.port → ℂ) :=
  Matrix.of (fun i j => weigh t.val x s (i,j))

variable [decEq : DecidableEq X] (hT : ∃ R : Matrix m.port X K, T * R = 1)
  (hs : ScorePair m s)

include hT

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
private lemma sheet (σ : K →+* ℂ) :
    ∃ R : Matrix m.port X ℂ, T.map σ * R = 1 := by
  obtain ⟨R,h⟩ := hT
  refine ⟨R.map σ, ?_⟩
  rw [← Matrix.map_mul, h]
  simp

include hs

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
private lemma scaled (t : PositiveTemperature) (σ : K →+* ℂ) :
    ∃ R : Matrix m.port X ℂ, scale t s (σ ∘ vec T) * R = 1 := by
  obtain ⟨r,a,-,he⟩ := hs
  obtain ⟨R,h⟩ := sheet hT σ
  refine ⟨Matrix.of (fun j k => ((Real.exp (a j/t.val) : ℂ))⁻¹ *
    (Real.exp (r k/t.val) : ℂ)⁻¹ * R j k), ?_⟩
  ext i k
  have ne (x : ℝ) : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
  calc
    _ = (Real.exp (r i/t.val) : ℂ) * (Real.exp (r k/t.val) : ℂ)⁻¹ * (T.map σ * R) i k := by
      rw [Matrix.mul_apply,Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [scale, Matrix.of_apply, weigh, he, add_div,Real.exp_add,Complex.ofReal_mul,
        Function.comp_apply, vec, Matrix.map_apply]
      field_simp
    _ = _ := by
      rw [h,Matrix.one_apply]; split
      · subst i; rw [mul_inv_cancel₀ (ne _), one_mul]
      · rw [mul_zero]

variable [Fintype X] [Nonempty X] (side : Side)

open OAI.NumberTheory.Transcendence.Schanuel.Spectrum

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
private lemma hot (t : PositiveTemperature) (z : EmbeddingPrice K t) :
    Antitone (hotHeight m T s side t z) ∧
    Tendsto (hotHeight m T s side t z) atTop (𝓝 (hotVol m T s side t z)) ∧
    |hotVol m T s side t z -
      t.val * depth (scale t s (z.1 ∘ vec T)) / Fintype.card X| ≤ m.foldCost := by
  let g : Gen X := ⟨m, scale t s (z.1 ∘ vec T), by
    -- cf Surj.of_right
    obtain ⟨R,h⟩ := scaled hT hs t z.1
    intro x
    exact ⟨R.mulVec x, by rw [Matrix.mulVec_mulVec,h, Matrix.one_mulVec]⟩⟩
  let b : VolumeData := ⟨t.val,z.2,side⟩
  have e : hotHeight m T s side t z = g.fee b := by
    ext h
    rw [Gen.fee, Gen.face_eq]
    rfl
  unfold hotVol
  rw [e]
  exact ⟨g.fee_anti b, g.tends_fee b, g.vol_near_depth b⟩

variable (D : Roof K S)

private lemma shot : Snapshot D m T s side := by
  have iso : Isometry side.hub := Isometry.of_dist_eq side.dist_hub
  have hz := sheet hT D.bench.incl
  have hn : T.map D.bench.incl ≠ 0 := by intro e; simp [e] at hz
  have hne : vec T ≠ 0 := by
    intro e
    apply hn; ext i j
    have f : T i j = 0 := congrFun e (i,j)
    simp [f]
  have e : coldHeight D m T s side =
      ray D.bench.z side.hub m.bank (T.map D.bench.incl) s := by
    unfold coldHeight price ray PortLayout.scene
    rw [show D.bench.incl ∘ vec T = vec (T.map D.bench.incl) from rfl]
  have cl : Tendsto (coldHeight D m T s side) atTop (𝓝 (coldVol D m T s side)) := by
    unfold coldVol
    rw [e]
    exact ray_limit D.bench.tight iso (M := m.bank) (s := s) hz (fun h => score hs (side.hub h))
  have hv := hot hT hs side
  refine ⟨?_,(by
    rw [e]
    exact ray_anti D.bench.tight iso (M := m.bank) (s := s) hn
      (fun h => score hs (side.hub h))),
    cl, fun t z => (hv t z).1, fun t z => (hv t z).2.1, ?_⟩
  · intro dec t σ
    obtain rfl : dec = decEq := Subsingleton.elim ..
    exact scaled hT hs t σ
  let L := Real.log (Fintype.card X)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := X)))
  have pr (h : ℝ) := prices (vec T) D _ hne _ (score hs (side.hub h))
  have lim (t z) : Tendsto (fun n : ℕ => hotHeight m T s side t z n) atTop
      (𝓝 (hotVol m T s side t z)) :=
    (hv t z).2.1.comp tendsto_natCast_atTop_atTop
  have meas (t) : Measurable (hotVol m T s side t) :=
    measurable_of_tendsto_metrizable (lim := tendsto_pi_nhds.mpr (lim t))
      (f := fun n z => hotHeight m T s side t z n)
      (hf := fun n => ((pr n).meas t).sub_const _)
  have hi (t) : Integrable (hotVol m T s side t) (marg D t) := by
    refine (integrable_event (v := none) (vec T)
      (fun y => m.foldCost + |t.val * depth (scale t s y) / Fintype.card X|)
      measurable_fst).mono' (meas t).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have tri (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
    exact le_trans (tri _ _) (add_le_add (hv t z).2.2 le_rfl)
  apply track _ _ _ (add_nonneg (height_nonneg _) (by positivity)) meas hi
  · intro t z hg
    apply le_of_tendsto_of_tendsto' (hv t z).2.1 (cl.add_const _)
    intro h
    unfold hotHeight coldHeight
    linarith only [(pr h).upper t z hg, mul_nonneg t.2.le hL]
  · intro t
    have il := integral_tendsto_of_tendsto_of_antitone
      (f := fun n z => hotHeight m T s side t z n)
      (fun _ => (ask_int _ _ _ _ _).sub (integrable_const _)) (hi t)
      (.of_forall fun z => (hv t z).1.comp_monotone Nat.mono_cast)
      (.of_forall (lim t))
    apply le_of_tendsto_of_tendsto' ((cl.comp tendsto_natCast_atTop_atTop).sub_const _) il
    intro n
    simp only [Function.comp_apply,coldHeight,hotHeight]
    rw [integral_sub (ask_int ..) (integrable_const _), integral_const,
      probReal_univ,one_smul]
    linarith only [(pr n).lower t]

end

public theorem SectorLimitLaws.of_prerequisites : SectorLimitLaws where
  panorama D :=
    { watch_full := watch_full D
      watch_prob := watch_prob D
      watch_valid := watch_valid D
      scope := exists_scope D
      together := likely_all D
      unweighted := fun L T _ => unweighted T D L
      prices := fun L T => prices T D L
      volumes := fun _ _ hT _ hs side => shot hT hs side D }
  stature := fun T _ => SectorLimits.stature T
  fixed := vista_singleton

end OAI.NumberTheory.Transcendence.PeriodBounds.SectorLimits
