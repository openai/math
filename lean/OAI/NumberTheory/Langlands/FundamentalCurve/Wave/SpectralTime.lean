module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Spectral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Add
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.PoleTrace
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsInduction
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.CylChar
import OAI.NumberTheory.Langlands.UnitProbe
import OAI.NumberTheory.Langlands.FrequencyAdd
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Passing from compact irreducibles to time-group characters
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup
open scoped ContDiff

variable {K : Type*} [Group K] [TopologicalSpace K]

public lemma poleTerm_comp_snd (X : URep.Class K) (h : ℝ → ℂ) :
    poleTerm (X.comp (.snd _ _)) h =
      X.mult 1 * (laplace h (1/2) + laplace h (-1/2)) := by
  classical
  induction X using URep.Class.induction with
  | zero => simp [poleTerm_zero]
  | step ρ X ih =>
    have he : ρ.val.comp (.snd _ _) = (TimeMode.irred (ρ, 0)).val := by
      apply URep.Class.char_injective
      funext z
      rw [URep.Class.char_comp]
      change ρ.char z.2 = (TimeMode.irred (ρ, 0)).char z
      erw [TimeMode.irred_char, TimeMode.char_apply]
      simp
    erw [URep.Class.comp_add, poleTerm_add, ih, URep.Class.mult_add, Nat.cast_add,
      add_mul, URep.Class.mult_val, he, poleTerm_irred]
    by_cases hρ : ρ = 1 <;> simp [hρ]

variable {Z : UDual K → Measure ℝ}

public lemma frequencyBound_combine (h : ∀ ρ, FrequencyBound (Z ρ))
    (X : URep.Class (TimeGroup K)) :
    FrequencyBound (combine Z X) := by
  induction X using URep.Class.mode_induction with
  | zero => rw [combine_zero]; exact FrequencyBound.zero
  | mode m => rw [combine_irred]; exact (h _).map_sub _
  | add X Y hx hy => rw [combine_add]; exact hx.add hy

public lemma frequencyBound_aggregate (h : ∀ ρ, FrequencyBound (Z ρ))
    (X : URep.Class K) : FrequencyBound (aggregate Z X) := by
  rw [← combine_comp_snd]
  exact frequencyBound_combine h _

variable {D : (TimeGroup K → ℂ) → ℂ}

private lemma mode_formula (s : Spectral D Z)
    (p : TimeMode K) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    D (fun z ↦ h z.1.toAdd * p.irred.val.char z) =
      poleTerm p.irred.val h - ∫ t, angFT h t ∂(combine Z p.irred.val) := by
  classical
  let e (x : ℝ) := Complex.exp (Complex.I * ↑(-p.2) * x)
  let g (x : ℝ) := e x • h x
  have ge : ContDiff ℝ ∞ e := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have gd : ContDiff ℝ ∞ g := ge.mul hd
  have gc : HasCompactSupport g := hc.mul_left (f := e)
  have he (z : TimeGroup K) : h z.1.toAdd * p.irred.val.char z = g z.1.toAdd * p.1.char z.2 := by
    change _ * p.irred.char z = _
    rw [TimeMode.irred_char, TimeMode.char_apply, ← mul_assoc,
      mul_comm (h _)]
    rfl
  have hm : MeasurableEmbedding (fun t ↦ t - p.2) :=
    (Homeomorph.subRight p.2).measurableEmbedding
  simp_rw [he]
  rw [s.formula _ gd gc, combine_irred, hm.integral_map, poleTerm_irred, homDim_triv]
  have ha (t : ℝ) : angFT g t = angFT h (t - p.2) :=
    (sub_eq_add_neg t p.2 ▸ angFT_exp_smul h (-p.2) t)
  have hl z : laplace g z = laplace h (z + Complex.I * ↑(-p.2)) :=
    laplace_exp_smul ..
  simp_rw [ha, hl]
  split <;> simp

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  {μ : Measure (TimeGroup K)}

omit [IsTopologicalGroup K] [CompactSpace K] in
public lemma Basic.zero (b : Basic D μ) : D 0 = 0 := by
  simpa using b.smul 0 cylTest_zero

public lemma Basic.sum (b : Basic D μ) {ι : Type*} {s : Finset ι}
    {f : ι → TimeGroup K → ℂ} (hf : ∀ i ∈ s, CylTest (f i)) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, b.zero]
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      b.add (hf _ (Finset.mem_insert_self ..))
        (cylTest_sum (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

public theorem Spectral.time (s : Spectral D Z) (b : Basic D μ) :
    TimeSpectral D (combine Z) where
  bound := frequencyBound_combine s.bound
  formula X h hd hc := by
    have hi (X : URep.Class (TimeGroup K)) : Integrable (angFT h) (combine Z X) := by
      obtain ⟨_,_,hb⟩ := angFT_shift_log_bound hd hc (frequencyBound_combine s.bound X)
      simpa using (hb 0).1
    have ht (X : URep.Class (TimeGroup K)) : CylTest (fun z ↦ h z.1.toAdd * X.char z) :=
      (cylTest_of_time hd hc).mul_right X.urep.cylSmooth_char
    induction X using URep.Class.mode_induction with
    | zero =>
      rw [poleTerm_zero, combine_zero]
      simp
      exact b.zero
    | mode m => exact mode_formula s m hd hc
    | add X Y hx hy =>
      have he : (fun z : TimeGroup K ↦ h z.1.toAdd * (X + Y).char z) =
          (fun z ↦ h z.1.toAdd * X.char z) + (fun z ↦ h z.1.toAdd * Y.char z) := by
        funext z; simp [mul_add]
      rw [he, b.add (ht X) (ht Y), hx, hy, poleTerm_add, combine_add,
        integral_add_measure (hi X) (hi Y)]
      abel

public theorem Spectral.formula_class (s : Spectral D Z) (b : Basic D μ)
    (X : URep.Class K) {h : ℝ → ℂ} (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    D (fun z ↦ h z.1.toAdd * X.char z.2) =
      X.mult 1 * (laplace h (1/2) + laplace h (-1/2)) -
        ∫ t, angFT h t ∂(aggregate Z X) := by
  have he := (s.time b).formula (X.comp (.snd _ _)) hd hc
  simp only [URep.Class.char_comp, poleTerm_comp_snd, combine_comp_snd] at he
  exact he

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
