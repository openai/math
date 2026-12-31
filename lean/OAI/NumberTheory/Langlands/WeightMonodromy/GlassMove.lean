module

public import OAI.NumberTheory.Langlands.EN.JAction.Action
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
import Mathlib.Tactic.Linarith

/-!
Radial sweeps through a sample Glass.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open MeasureTheory Analysis.Langlands.Square EN Set

variable {m : Mode} {w b : ℝ} {f : Image}

public theorem Fits.dial (h : Fits m w b f) {s} (hs : s ∈ Icc (0 : ℝ) 1) :
    Fits m w b (s • f) :=
  h.of_le (h.toFrame.smul hs.1) (by
    filter_upwards [h.nonneg] with x hx
    exact mul_le_of_le_one_left hx hs.2)

namespace Glass

variable {B : Bank} {A : AL} {k : ℕ} {W : Image → Em B.geo A}
  (L : Glass B k (Fits m w b) W)
include L

theorem dist_radial (hf : Fits m w b f)
    {s t} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (le : s ≤ t) :
    dist (W (s • f)).state (W (t • f)).state =
      (t-s) * Real.sqrt (k * ∫ x, f x ^ 2 ∂rays) := by
  have n : 0 ≤ (k : ℝ) * ∫ x, f x ^ 2 ∂rays := mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  rw [← sq_eq_sq₀ dist_nonneg
    (mul_nonneg (sub_nonneg.mpr le) (Real.sqrt_nonneg _)),
    mul_pow, Real.sq_sqrt n, Em.dist_state, L.dist_sq (hf.dial hs) (hf.dial ht)]
  · have e (x) : ((s • f) x - (t • f) x) ^ 2 = (t-s)^2 * f x ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp only [e, integral_const_mul]; ring
  · obtain ⟨_,narrow,band⟩ := hf.narrow
    exact (hf.dial hs).sup (hf.dial ht) narrow (band.smul _) (band.smul _)

public theorem rotate {Ω : Type*} {H : Submodule ℝ (Ω → ℝ)} (j : JAction B.geo H)
    (hf : Fits m w b f) {s : Ω → ℝ} (hs : s ∈ H) (ok : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    j.good (fun i => (W (s i • f)).state) ∧
      (fun i => lon (W (s i • f)).state) ∈ H := by
  constructor
  · let D := Real.sqrt (k * ∫ x, f x ^ 2 ∂rays)
    have z : 0 ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have t : 1 ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    refine j.point (j.const (W ((0:ℝ) • f)).state) (j.const (W ((1:ℝ) • f)).state)
      (j.const_mem D) (H.smul_mem D hs) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [L.dist_radial hf z t z.2, sub_zero, one_mul]
    · rw [L.dist_radial hf z (ok i) (ok i).1, sub_zero, mul_comm]; rfl
    · rw [L.dist_radial hf (ok i) t (ok i).2, sub_mul, one_mul, mul_comm (s i)]; rfl
  · have e (i) : lon (W (s i • f)).state = (k * ∫ x, f x ∂rays) * s i := by
      rw [L.lon_eq (hf.dial (ok i))]
      simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
      ring
    simp only [e]; exact H.smul_mem _ hs

end Glass
end OAI.NumberTheory.Langlands.WeightMonodromy.MT

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open MT EN Analysis.Langlands.Square MeasureTheory Filter

variable {p : ℕ} [Fact p.Prime]

public lemma one_lt_p (p : ℕ) [Fact p.Prime] : (1:ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out (p := p.Prime)).one_lt

public lemma band_fit (A : Sample p 1) {s h : ℝ} {l : ℕ} (hh : 0 ≤ h)
    (he : h * Real.exp (-s) * (p:ℝ)^l ≤ Real.log p / 2)
    {g} (hg : Mask g (Set.Ico s (s + Real.log p))) (ht : TopLE g h) :
    let f := slab (Set.Ico s (s + Real.log p)) (fun _ => h)
    WFit .base A l g ∧ WFit .base A l f ∧ g ≤ᵐ[rays] f := by
  intro f
  let I := Set.Ico s (s + Real.log p)
  have w : Narrow A.width I :=
    ⟨s,fun _ hx => ⟨hx.1, hx.2.le.trans (by gcongr; exact A.log_le_width)⟩⟩
  have hm : Mask f I :=
    mask_slab w measurableSet_Ico (memLp_const _) (Eventually.of_forall fun _ => hh)
  have top : TopLE f h := topLE_slab I hh (Eventually.of_forall fun _ => le_rfl)
  have hf : WFit .base A l f := by
    refine Fits.of_mask hm w fun _ => (top.energy hh hm.band
      (show s ∈ lowerBounds I from fun _ hx => hx.1)).enlarge ?_
    have hp := one_lt_p p
    have hl := Real.log_pos hp
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans hp) _)).mpr
    rw [mul_comm _ h]; exact he.trans (by nlinarith)
  have le : g ≤ᵐ[rays] f := by
    filter_upwards [ht,hg.band,hm.nonneg] with x hx b hn
    by_cases hz : g x = 0
    · rwa [hz]
    · exact hx.trans (slab_of_mem (fun _ => h) (b hz)).ge
  exact ⟨hf.of_le hg.toFrame le,hf,le⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
