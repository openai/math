module

public import OAI.Yamabe.TorusCap.DiskBundle.Basic
public import OAI.Yamabe.Manifolds.Tube.Identification

/-!
Inverting the polar parametrization. As an application, the r>3/4 part
of DiskBundle is a collar, with parameter s=1−r increasing into the cap.
-/

namespace OAI

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap.DiskBundle

open Manifolds Set

/-- Angle in turns; zero at the origin. -/
def arg (z : ℂ) : UnitAddCircle :=
  if h : z = 0 then 0 else
    (AddCircle.homeomorphCircle one_ne_zero).symm ⟨z / ‖z‖, by
      change z / ‖z‖ ∈ Metric.sphere (0 : ℂ) 1
      simp [h]⟩

lemma toCircle_arg {z : ℂ} (hz : z ≠ 0) :
    (AddCircle.toCircle (arg z) : ℂ) = z / ‖z‖ := by
  rw [arg, dite_eq_right hz, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg Subtype.val ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _)

lemma norm_mul_toCircle_arg (z : ℂ) :
    ‖z‖ * (AddCircle.toCircle (arg z) : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [toCircle_arg hz]
  rw [mul_div_cancel₀ _ (by simp [hz])]

lemma arg_mul_toCircle (u : UnitAddCircle) {r : ℝ} (hr : 0 < r) :
    arg (r * (AddCircle.toCircle u : ℂ)) = u := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  rw [toCircle_arg (by simp [hr.ne'])]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Circle.norm_coe, mul_one]
  rw [mul_div_cancel_left₀ _ (by simp [hr.ne'])]

lemma arg_markedPolar (p : Slope) {v : ℝ × Tor3} (h : 0 < v.1) :
    arg (markedPolar p v).1 = -v.2 1 :=
  arg_mul_toCircle _ h

/-- Inverse of `cyl` for positive radius (and a section globally). -/
def uncyl (p : Slope) (w : ℂ × CoreTorus) : ℝ × Tor3 :=
  (radius w, ![w.2.1 + p.multiplicity • arg w.1, -arg w.1, w.2.2 + p.index • arg w.1])

lemma uncyl_fst (p : Slope) (w) : (uncyl p w).1 = radius w := rfl

lemma markedPolar_uncyl (p : Slope) (w) : markedPolar p (uncyl p w) = w := by
  simp [markedPolar, polar, uncyl, radius, norm_mul_toCircle_arg]

lemma uncyl_markedPolar (p : Slope) {v : ℝ × Tor3} (h : 0 < v.1) : uncyl p (markedPolar p v) = v := by
  simp only [uncyl, radius_markedPolar, abs_of_pos h, arg_markedPolar _ h]
  refine Prod.ext rfl ?_
  funext i; fin_cases i <;> simp [markedPolar, polar]

lemma val_injective : Function.Injective val := by
  intro w w' e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  exact Prod.ext (Subtype.ext e1) e2

lemma radius_val_mem (w) : radius (val w) ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, w.1.2⟩

lemma ann_uncyl (p : Slope) (w : DiskBundle) : ann p (uncyl p (val w)) = w :=
  val_injective (by rw [val_ann _ _ (radius_val_mem w), markedPolar_uncyl])

/-- Collar parameter s ↔ radius. -/
def reverseRadius (v : ℝ × Tor3) : ℝ × Tor3 := (1 - v.1, v.2)

lemma reverseRadius_reverseRadius (v) : reverseRadius (reverseRadius v) = v := by simp [reverseRadius]

/-- One-sided collar of the cap. -/
def tube (p : Slope) : Tube DiskBundle Tor3 where
  side := .pos
  width := 1 / 4
  width_pos := by norm_num
  embedding v := ann p (reverseRadius v)
  inv w := reverseRadius (uncyl p (val w))
  left_inv := by
    intro v hv
    obtain ⟨h0, h1⟩ : v.1 ∈ Ico (0 : ℝ) (1 / 4) := hv.1
    have hp : 0 < (reverseRadius v).1 := by change 0 < 1 - v.1; linarith
    dsimp only
    rw [val_ann _ _ ⟨hp.le, sub_le_self _ h0⟩, uncyl_markedPolar _ hp, reverseRadius_reverseRadius]

lemma tube_side (p) : (tube p).side = .pos := rfl
lemma tube_width (p) : (tube p).width = 1 / 4 := rfl
lemma tube_emb (p v) : tube p v = ann p (reverseRadius v) := rfl
lemma tube_inv (p w) : (tube p).inv w = reverseRadius (uncyl p (val w)) := rfl
lemma tube_span (p) : (tube p).span = Ico (0 : ℝ) (1 / 4) := rfl

lemma mem_tube_domain {p v} : v ∈ (tube p).domain ↔ v.1 ∈ Ico (0 : ℝ) (1 / 4) :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

lemma tube_r_mem {p v} (hv : v ∈ (tube p).domain) : (reverseRadius v).1 ∈ Ioc (3 / 4 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := mem_tube_domain.mp hv
  change 3 / 4 < 1 - v.1 ∧ 1 - v.1 ≤ 1
  constructor <;> linarith

lemma val_tube {p v} (hv : v ∈ (tube p).domain) : val (tube p v) = markedPolar p
    (reverseRadius v) := by
  obtain ⟨h0, h1⟩ := tube_r_mem hv
  exact val_ann _ _ ⟨by linarith, h1⟩

lemma radius_val_tube {p v} (hv : v ∈ (tube p).domain) : radius (val (tube p v)) = 1 - v.1 := by
  rw [val_tube hv, radius_markedPolar, abs_of_pos (lt_trans (by norm_num) (tube_r_mem hv).1)]
  rfl

lemma tube_right (p w) : tube p ((tube p).inv w) = w := by
  rw [tube_emb, tube_inv, reverseRadius_reverseRadius, ann_uncyl]

lemma mem_tube_range {p w} : w ∈ (tube p).range ↔ 3 / 4 < radius (val w) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [radius_val_tube hv]; exact (tube_r_mem hv).1
  · intro h
    refine ⟨(tube p).inv w, mem_tube_domain.mpr ?_, tube_right p w⟩
    exact ⟨sub_nonneg.mpr (radius_val_mem w).2, show 1 - radius (val w) < _ by linarith⟩

lemma mem_tube_seam {p w} : w ∈ (tube p).seam ↔ radius (val w) = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [Tube.centralSlice, radius_val_tube (mem_tube_domain.mpr ⟨le_refl 0, (tube p).width_pos⟩)]; simp
  · intro h
    use ((tube p).inv w).2
    rw [Tube.centralSlice, show (0 : ℝ) = ((tube p).inv w).1 from (sub_eq_zero.mpr h.symm).symm]
    exact tube_right p w

end Yamabe.TorusCap.DiskBundle

end

end

end OAI
