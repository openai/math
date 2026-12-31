
module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Flare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed tie active branches & wages

See `Flare`. All colors represent sections homogeneous of slope `1/w` by
adding the *terminal section* to fill up the slope in each branch. At any
near activity the filler carries zero valuation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Flare

open Shade
variable {I : Type*} [LinearOrder I] [OrderTop I]

def mul (f : Flare I) : Shade I → ℝ
| .hi _ _ => 1 / f.w
| .lo i _ => 1 / f.t i
| .tip => 0

def plug (f : Flare I) (c : Shade I) := 1 / f.w - f.mul c

def flower (f : Flare I) (x : I → ℝ) (c : Shade I) :=
  f.toll x c + f.plug c * x ⊤

lemma mul_pos (f : Flare I) (c : Shade I) (h : c ≠ tip) : 0 < f.mul c := by
  cases c with
  | hi => exact one_div_pos.mpr f.slim
  | lo _ e => exact one_div_pos.mpr (f.pos e)
  | tip => contradiction

lemma plug_nonneg (f : Flare I) (c : Shade I) : 0 ≤ f.plug c := by
  refine sub_nonneg.mpr ?_
  cases c with
  | hi => exact le_rfl
  | lo _ e =>
    exact one_div_le_one_div_of_le f.slim (by linarith only [f.three e,f.thin])
  | tip => exact le_of_lt (one_div_pos.mpr f.slim)

lemma toll_linear (f : Flare I) (x : I → ℝ) (c : Shade I) :
    f.toll x c = f.toll (fun _ => 0) c + f.mul c * x c.idx := by
  cases c <;> simp only [toll,mul,idx] <;> ring

variable {f : Flare I} {x : I → ℝ} {b : ℝ} {c : Shade I}

lemma Glow.toll_le (g : f.Glow x b) (c : Shade I) : f.toll x c ≤ f.flower x c :=
  le_add_of_nonneg_right (mul_nonneg (f.plug_nonneg _) (g.nonneg _))

lemma Glow.tip_hot (_g : f.Glow x b) (h : f.hot x b tip) : 0 ≤ b := by
  change f.D - 1 ≤ b + f.slack at h
  linarith only [f.vast,h,f.tiny]

lemma Glow.filler_zero (g : f.Glow x b) (h : f.hot x b c) (p : 0 < f.plug c) :
    x ⊤ = 0 := by
  apply g.terminal
  cases c with
  | hi => simp [plug,mul] at p
  | lo => exact g.bright h
  | tip => linarith only [g.tip_hot h]

lemma Glow.flower_eq (g : f.Glow x b) (h : f.hot x b c) :
    f.flower x c = f.toll x c := by
  rcases (f.plug_nonneg c).eq_or_lt with e|p
  · simp [flower,← e]
  simp [flower,g.filler_zero h p]

/-- At scale s, for color c the meter may price the exact section x_i,
a high tax, or only zero if a shallower unit is present. -/
def Accept (f : Flare I) (x : I → ℝ) (c : Shade I) (s p : ℝ) : Prop :=
  p = x c.idx ∨ 3 * s * f.t c.idx ≤ p ∨
  (0 ≤ p ∧ ∃ i < c.idx, x i = 0)

lemma Glow.wage_tax (_g : f.Glow x b) {p s}
    (age : 1 ≤ s) (scale : b+1 ≤ s)
    (tax : 3*s*f.t c.idx ≤ p) (hc : c ≠ tip) :
    b + f.slack ≤ f.toll (fun _ => p) c := by
  cases c with
  | tip => contradiction
  | hi i e =>
    simp only [idx] at tax
    refine (le_div_iff₀ f.slim).mpr (le_trans ?_ (show s ≤ p - f.t i by
      linarith only [tax, age, mul_le_mul_of_nonneg_left (f.three e) (show 0 ≤ s by linarith),
        le_mul_of_one_le_left (f.pos e).le age]))
    calc
      _ ≤ s * f.w := mul_le_mul_of_nonneg_right (by linarith only [scale,f.tiny]) f.slim.le
      _ ≤ _ := mul_le_of_le_one_right (by linarith only [age]) f.thin
  | lo i e =>
    simp only [idx] at tax
    refine (le_div_iff₀ (f.pos e)).mpr ?_
    linarith only [tax,mul_le_mul_of_nonneg_right scale (f.pos e).le,f.slim_tiny e,
      le_mul_of_one_le_left (f.pos e).le age,f.three e,f.off_small i]

lemma Glow.wage_free (g : f.Glow x b) {p}
    (bot : 0 ≤ p) (unit : ∃ i < c.idx, x i = 0)
    (hc : c ≠ tip) :
    b + f.slack ≤ f.toll (fun _ => p) c := by
  obtain ⟨i,l,h⟩ := unit
  have neg := g.hi i (l.trans_le le_top).ne
  rw [h] at neg
  have drop := f.drop l
  cases c with
  | tip => contradiction
  | hi j e =>
    simp only [idx] at drop
    refine (le_div_iff₀ f.slim).mpr ?_
    linarith only [neg, drop, bot, f.three e,
      mul_le_of_le_one_right f.small.le f.thin, f.tiny]
  | lo j e =>
    simp only [idx] at drop
    have l4 : b ≤ -2 :=
      le_of_mul_le_mul_right (by linarith only [neg, drop, f.three e, f.thin]) f.slim
    refine (le_div_iff₀ (f.pos e)).mpr ?_
    linarith only [mul_le_mul_of_nonneg_right l4 (f.pos e).le, f.three e,
      f.slim_tiny e,f.off_small j,bot]

lemma Glow.wage (g : f.Glow x b) {p s}
    (age : 1 ≤ s) (scale : b+1 ≤ s)
    (paid : f.Accept x c s p) (hc : c ≠ tip) :
    min (f.toll x c) (b + f.slack) ≤
      f.toll (fun _ => 0) c + f.mul c * p := by
  rcases paid with rfl|tax|⟨bot,unit⟩
  · rw [← toll_linear]
    exact min_le_left _ _
  all_goals
    apply le_trans (min_le_right _ _)
    rw [← toll_linear f (fun _ => p) c]
  · exact g.wage_tax age scale tax hc
  · exact g.wage_free bot unit hc

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Flare
