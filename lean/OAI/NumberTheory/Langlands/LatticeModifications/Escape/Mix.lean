module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.LinearCombination

/-!
# Positive mixing of depth profiles

Orthant concavity plus monotonicity and nonnegativity in one property.
-/

open Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.Escape

@[expose] public section
variable {D : Type*}

def Pos (x : D → ℝ) : Prop := ∀ d, 0 < x d

/-- Weighted comparison, restricted to the open positive orthant. -/
def Mix (f : (D → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y z⦄, Pos x → Pos y → Pos z → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b ≤ 1 →
    (∀ d, a*x d + b*y d ≤ z d) → a*f x + b*f y ≤ f z

end


public section

namespace Mix
variable {D : Type*} {f : (D → ℝ) → ℝ} {x y z : D → ℝ}

theorem scale (h : Mix f) (hx : Pos x) (hy : Pos y) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hab : ∀ d, a*x d ≤ y d) : a*f x ≤ f y := by
  simpa using h hx hx hy ha (show (0:ℝ) ≤ 0 from le_rfl) (by simpa) (by simpa)

theorem nonneg (h : Mix f) (hx : Pos x) : 0 ≤ f x := by
  simpa using h.scale hx hx (a := 0) le_rfl zero_le_one (by simpa using fun d => (hx d).le)

theorem mono (h : Mix f) (hx : Pos x) (hxy : x ≤ y) : f x ≤ f y := by
  simpa using h.scale hx (fun d => (hx d).trans_le (hxy d)) zero_le_one le_rfl (by intro d; simpa using hxy d)

/-- Cross multiplied subhomogeneity. -/
theorem bound_mul (h : Mix f) (hx : Pos x) (hy : Pos y) {s t a : ℝ} (hs : 0 < s) (ht : s ≤ t)
    (hst : ∀ d, s*y d ≤ t*x d) (ha : f x ≤ a*s) : f y ≤ a*t := by
  have ht' := hs.trans_le ht
  have l : s/t * f y ≤ f x :=
    h.scale hy hx (by positivity) ((div_le_one ht').mpr ht) fun d => by
      rw [div_mul_eq_mul_div, div_le_iff₀' ht']
      exact hst d
  rw [div_mul_eq_mul_div, div_le_iff₀' ht'] at l
  apply le_of_mul_le_mul_left _ hs
  linear_combination t * ha + l

theorem pick (h : Mix f) {I : Type*} [Fintype I] [Nonempty I] (x : I → D → ℝ)
    (hx : ∀ i, Pos (x i)) (hxy : ∀ d, ∑ i, x i d ≤ Fintype.card I * y d) :
    ∃ i, f (x i) ≤ f y := by
  let S := {z : D → ℝ | Pos z}
  have c : Convex ℝ S := by
    intro a ha b hb s t hs ht hst d
    exact convex_Ioi (0:ℝ) (ha d) (hb d) hs ht hst
  have co : ConcaveOn ℝ S f := ⟨c, fun _ ha _ hb _ _ hs ht hst =>
    h ha hb (c ha hb hs ht hst) hs ht hst.le fun _ => le_rfl⟩
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by unfold k; exact_mod_cast Fintype.card_pos (α := I)
  let w (_ : I) := k⁻¹
  have w₀ : ∀ i ∈ univ, 0 ≤ w i := fun _ _ => (inv_pos.mpr hk).le
  have w₁ : ∑ i, w i = 1 := by simp [w, k]
  have w₂ : ∀ i ∈ univ, x i ∈ S := fun i _ => hx i
  by_contra! hh
  refine lt_irrefl (f y) ?_
  calc
    _ = ∑ i, w i * f y := by rw [← sum_mul, w₁, one_mul]
    _ < ∑ i, w i * f (x i) :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        mul_lt_mul_of_pos_left (hh i) (inv_pos.mpr hk)
    _ ≤ _ := co.le_map_sum w₀ w₁ w₂
    _ ≤ f y := h.mono (c.sum_mem w₀ w₁ w₂) fun d => by
      simp only [sum_apply, Pi.smul_apply, smul_eq_mul, w, ← mul_sum]
      simpa [inv_mul_le_iff₀ hk] using hxy d

end Mix
variable {D : Type*} {f : (D → ℝ) → ℝ}

/-- The weak inequality follows already if we have strict-input mix with normalized weights,
by interpolating once more near zero. -/
theorem mix_of_slack
    (hl : ∀ ⦃x⦄, Pos x → 0 ≤ f x)
    (hm : ∀ ⦃x y z⦄, Pos x → Pos y → Pos z → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b = 1 →
      (∀ d, a*x d + b*y d < z d) → a*f x + b*f y ≤ f z) : Mix f := by
  have hstrict : ∀ ⦃x y z⦄, Pos x → Pos y → Pos z → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b < 1 →
      (∀ d, a*x d + b*y d < z d) → a*f x + b*f y ≤ f z := by
    intro x y z hx hy hz a b ha hb hab hxy
    have ha' : 0 < 1-a := by linarith
    have hba : b/(1-a) < 1 := (div_lt_one ha').mpr (by linarith)
    let t := b/(1-a)
    have ht : 0 ≤ t := div_nonneg hb ha'.le
    have he : (1-a)*t = b := by exact mul_div_cancel₀ _ ha'.ne'
    let w d := (z d - a*x d - b*y d)/4
    have hw : Pos w := fun d => by unfold w; linarith [hxy d]
    let v d := t*y d + 2*w d
    have hv : Pos v := fun d => add_pos_of_nonneg_of_pos (mul_nonneg ht (hy d).le)
      (mul_pos (by norm_num) (hw d))
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr hba.le
    have h₁ := hm hy hw hv ht ht' (by ring) (fun d => by unfold v; nlinarith [hw d])
    have h₂ := hm hx hv hz ha ha'.le (by ring) (fun d => by
      have ww : 4*w d = z d - a*x d - b*y d := by unfold w; ring
      unfold v
      linear_combination (y d)*he + ww + 2 * ((hw d) : 0 < w d)
        + 2 * mul_nonneg ha (hw d).le)
    linear_combination (1-a)*h₁ + h₂ - f y * he + (1-a)*(1-t)*(hl hw)
  intro x y z hx hy hz a b ha hb hab hxyz
  by_contra! h
  set v := a*f x + b*f y
  have hv : 0 < v := lt_of_le_of_lt (hl hz) h
  obtain ⟨r, hr, hr'⟩ := exists_between ((div_lt_one hv).mpr h)
  have hr₀ : 0 < r := lt_of_le_of_lt (div_nonneg (hl hz) hv.le) hr
  have e := hstrict hx hy hz (mul_nonneg hr₀.le ha) (mul_nonneg hr₀.le hb)
    (by linear_combination r*hab + hr') fun d => by
      linear_combination r*hxyz d + mul_pos (sub_pos.mpr hr') (hz d)
  apply lt_irrefl (f z)
  rw [div_lt_iff₀ hv] at hr
  unfold v at hr
  linear_combination hr + e

end
end OAI.NumberTheory.Langlands.LatticeModifications.Escape
