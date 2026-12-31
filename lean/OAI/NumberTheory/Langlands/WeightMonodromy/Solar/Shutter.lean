module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Strongly decreasing detector exposures

Pointwise comparison lemmas for the seam detector. Positive parts written with `max x 0`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

variable {l h : ℝ} {g j : ℝ → ℝ}

/-- Secants in $[-h,-l]$; stable under lattice operations. -/
def Falls (l h : ℝ) (g : ℝ → ℝ) : Prop :=
  Antitone (fun x => g x + l * x) ∧ Monotone (fun x => g x + h * x)

namespace Falls

theorem min (hg : Falls l h g) (hj : Falls l h j) : Falls l h (fun x => min (g x) (j x)) :=
  ⟨fun _ _ hxy => by
      simp only [← min_add_add_right]
      exact min_le_min (hg.1 hxy) (hj.1 hxy),
   fun _ _ hxy => by
      simp only [← min_add_add_right]
      exact min_le_min (hg.2 hxy) (hj.2 hxy)⟩

theorem max (hg : Falls l h g) (hj : Falls l h j) : Falls l h (fun x => max (g x) (j x)) :=
  ⟨fun _ _ hxy => by
      simp only [← max_add_add_right]
      exact max_le_max (hg.1 hxy) (hj.1 hxy),
   fun _ _ hxy => by
      simp only [← max_add_add_right]
      exact max_le_max (hg.2 hxy) (hj.2 hxy)⟩

theorem mono {l' h' : ℝ} (hg : Falls l h g) (ll : l' ≤ l) (hh : h ≤ h') : Falls l' h' g := by
  constructor
  · intro x y hxy
    linear_combination hg.1 hxy +
      mul_nonneg (sub_nonneg.mpr ll) (sub_nonneg.mpr hxy)
  · intro x y hxy
    linear_combination hg.2 hxy +
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hxy)

theorem line {k : ℝ} (a : ℝ) (hl : l ≤ k) (hh : k ≤ h) :
    Falls l h (fun x => a - k * x) := by
  refine mono (l := k) (h := k) ?_ hl hh
  constructor <;> intro x y hxy <;> simp

theorem scale {r : ℝ} (hg : Falls l h g) (hr : 0 ≤ r) :
    Falls (r * l) (r * h) (fun x => r * g x) := by
  constructor
  · intro x y hxy
    simpa only [mul_assoc, ← mul_add] using mul_le_mul_of_nonneg_left (hg.1 hxy) hr
  · intro x y hxy
    simpa only [mul_assoc, ← mul_add] using mul_le_mul_of_nonneg_left (hg.2 hxy) hr

theorem atLeft {x f : ℝ} (hg : Falls l h g) (hf : g f = 0) (hx : x ≤ f) :
    l * (f - x) ≤ g x ∧ g x ≤ h * (f - x) := by
  constructor
  · linear_combination hg.1 hx - hf
  · linear_combination hg.2 hx + hf

theorem atRight {x f : ℝ} (hg : Falls l h g) (hf : g f = 0) (hx : f ≤ x) :
    h * (f - x) ≤ g x ∧ g x ≤ l * (f - x) := by
  constructor
  · linear_combination hg.2 hx - hf
  · linear_combination hg.1 hx + hf

end Falls

noncomputable def curtain (g : ℝ → ℝ) (S x : ℝ) := max (-(S * x)) (g x)

/--
Right mask exposure $g$ as a function of horizontal frequency $x$.
Crosses zero at $x=f$ (or is nonpositive at zero if $f=0$).
-/
structure Shutter (g : ℝ → ℝ) (f l h S : ℝ) : Prop where
  f_nonneg : 0 ≤ f
  l_nonneg : 0 ≤ l
  le_hi : l ≤ h
  lt : h < S
  falls : Falls l h g
  nonpos : g f ≤ 0
  contact : 0 < f → g f = 0

namespace Shutter

variable {f S : ℝ}

theorem hi_nonneg (d : Shutter g f l h S) : 0 ≤ h := d.l_nonneg.trans d.le_hi

theorem pos (d : Shutter g f l h S) : 0 < S := d.hi_nonneg.trans_lt d.lt

theorem root (d : Shutter g f l h S) : curtain g S f = 0 := by
  rcases d.f_nonneg.eq_or_lt with rfl | hp
  · simp [curtain, d.nonpos]
  · simp [curtain, d.contact hp, mul_nonneg d.pos.le hp.le]

theorem falls_curtain (d : Shutter g f l h S) : Falls l S (curtain g S) := by
  refine Falls.max ?_ (d.falls.mono le_rfl d.lt.le)
  simpa only [zero_sub] using Falls.line 0 (d.le_hi.trans d.lt.le) (le_refl S)

/-- Pointwise identity for paying from detector to outer seam. -/
theorem refund (d : Shutter g f l h S) (x : ℝ) :
    max (curtain g S x) 0 + max (S * (f - x) - curtain g S x) 0 =
      max (S * (f - x)) 0 := by
  rcases le_total x f with hx | hx
  · obtain ⟨hl, hh⟩ := d.falls_curtain.atLeft d.root hx
    have hy := (mul_nonneg d.l_nonneg (sub_nonneg.mpr hx)).trans hl
    rw [max_eq_left hy, max_eq_left (sub_nonneg.mpr hh), max_eq_left (hy.trans hh)]
    exact add_sub_cancel _ _
  · obtain ⟨hh, hl⟩ := d.falls_curtain.atRight d.root hx
    have hy := hl.trans (mul_nonpos_of_nonneg_of_nonpos d.l_nonneg (sub_nonpos.mpr hx))
    rw [max_eq_right hy, max_eq_right (sub_nonpos.mpr hh), max_eq_right (hh.trans hy), add_zero]

private theorem hinge {a b : ℝ} (h : 0 ≤ a ∧ a ≤ b ∨ b ≤ a ∧ a ≤ 0) (u v : ℝ) :
    max (b + u) v - v - max b 0 ≤ max (a + u - v) 0 - max a 0 := by
  rw [← max_sub_sub_right, sub_self]
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [max_eq_left ha, max_eq_left (ha.trans hb), ← max_sub_sub_right, ← max_sub_sub_right]
    apply max_le_max
    · exact le_of_eq (by ring)
    · exact sub_le_sub_left hb _
  · rw [max_eq_right ha, max_eq_right (hb.trans ha), sub_zero, sub_zero]
    exact max_le_max (by linear_combination hb) le_rfl

/--
Calibration when testing against a pulse: horizontal shear by $u$, left
$zf$, on the negative-frequency half only subtract the comparison gain
(max curtain minus max tap); on the nonnegative half also center $zf$.
-/
theorem calibration {u z : ℝ} (d : Shutter g f l h S) (hu : u ≤ l)
    (hz : z ≤ l) (x : ℝ) :
    max (curtain g S x + u * x) (z * f)
      - (if x < 0 then u * x else z * f) - max (curtain g S x) 0
    ≤ if x < 0 then 0
      else max ((l - z) * f - (l - u) * x) 0 - max (l * (f - x)) 0 := by
  split
  · rename_i hx
    rw [max_eq_left]
    · rw [add_sub_cancel_right]
      exact sub_nonpos.mpr (le_max_left _ _)
    · linear_combination (d.falls_curtain.atLeft d.root (hx.le.trans d.f_nonneg)).1 +
        mul_le_mul_of_nonneg_right hz d.f_nonneg + mul_le_mul_of_nonpos_right hu hx.le
  · rw [show (l - z) * f - (l - u) * x = l * (f - x) + u * x - z * f by ring]
    apply hinge
    rcases le_total x f with hx | hx
    · exact Or.inl ⟨mul_nonneg d.l_nonneg (sub_nonneg.mpr hx),
        (d.falls_curtain.atLeft d.root hx).1⟩
    · exact Or.inr ⟨(d.falls_curtain.atRight d.root hx).2,
        mul_nonpos_of_nonneg_of_nonpos d.l_nonneg (sub_nonpos.mpr hx)⟩

/-- Penalty surcharge localized in the contact strip. -/
theorem penalty {x y e : ℝ} (d : Shutter g f l h S) (he : 0 ≤ e)
    (ht : -(S * x) ≤ y) (hd : curtain g S x ≤ y + e) :
    max (S * (f - x) - y) 0 ≤ max (S * (f - x) - curtain g S x) 0 +
      (if 0 < f ∧ -h * f / (S - h) ≤ x ∧ x ≤ f + e / (S - h) then e else 0) := by
  apply max_le
  · split
    · linear_combination hd + le_max_left (S * (f - x) - curtain g S x) 0
    rename_i hn
    rw [add_zero]
    by_contra! hb
    have hs : 0 < S * (f - x) - y := (le_max_right _ _).trans_lt hb
    have hyc : y < curtain g S x := by
      linear_combination (le_max_left _ _).trans_lt hb
    have hyg : y < g x := (lt_max_iff.mp hyc).resolve_left ht.not_gt
    have hf : 0 < f := d.f_nonneg.lt_of_ne
      (by rintro rfl; rw [zero_sub, mul_neg] at hs; exact ht.not_gt (sub_pos.mp hs))
    apply hn
    refine ⟨hf, (div_le_iff₀ (sub_pos.mpr d.lt)).mpr ?_, ?_⟩
    · rcases le_total x f with hx | hx
      · linear_combination (d.falls.atLeft (d.contact hf) hx).2 + hyg.le + ht
      · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.hi_nonneg) hf.le).trans
          (mul_nonneg (hf.le.trans hx) (sub_pos.mpr d.lt).le)
    · rw [← sub_le_iff_le_add', le_div_iff₀ (sub_pos.mpr d.lt)]
      rcases le_total x f with hx | hx
      · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr d.lt).le).trans he
      · have hge : g x ≤ y + e := (le_max_right (-(S * x)) _).trans hd
        linear_combination hs.le + (d.falls.atRight (d.contact hf) hx).1 + hge
  · exact add_nonneg (le_max_right _ _) (by split; exacts [he, le_rfl])

end Shutter
end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
