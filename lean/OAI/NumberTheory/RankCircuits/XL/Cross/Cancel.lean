module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Corner
public import OAI.NumberTheory.RankCircuits.XL.Cross.Strict

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

private def wedge (x y : P) : ℤ :=
  tick (Arc ∞ x o₀) * tick (Arc o₀ y o₁) -
  tick (Arc ∞ y o₀) * tick (Arc o₀ x o₁)

private theorem wedge_support {x y : P} (h : wedge x y ≠ 0) :
    link x y o₀ ∞ ≠ 0 := by
  rw [wedge, ← tick_and, ← tick_and] at h
  apply link_ne_zero.mpr
  by_cases hl : Arc ∞ x o₀ ∧ Arc o₀ y o₁
  · exact .inl ⟨hl.1, (arc_short.mp hl.2).1.rot⟩
  by_cases hr : Arc ∞ y o₀ ∧ Arc o₀ x o₁
  · exact .inr ⟨hr.1, (arc_short.mp hr.2).1.rot⟩
  exact (h (by rw [tick_not hl, tick_not hr, sub_self])).elim

private theorem split (x : P) :
    tick (Arc o₀ x ∞) = tick (Arc o₀ x o₁) + tick (Arc o₁ x ∞) + tick (x = o₁) := by
  rw [arc_short, ← arc_rot (a := ∞) (b := o₀), ← arc_rot (a := ∞) (b := o₁)]
  cases x using OnePoint.rec with
  | infty => simp
  | coe t =>
    rcases lt_trichotomy t 1 with h|rfl|h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne', zero_lt_one.trans h]

private theorem cocycle (x y : P) :
    link x y o₀ ∞ =
      wedge x y - wedge (sgQ twist • x) (sgQ twist • y) +
      tick (Tip x y) - tick (Tip y x) := by
  have ht (z : P) : Arc ∞ (sgQ twist • z) o₀ ↔ Arc o₁ z ∞ := by
    simpa only [twist_one, twist_infty] using
      (arc_map (a := o₁) (b := z) (c := ∞) (sgQ twist))
  have hu (z : P) : Arc o₀ (sgQ twist • z) o₁ ↔ Arc ∞ z o₀ := by
    simpa only [twist_infty, twist_zero] using
      (arc_map (a := ∞) (b := z) (c := o₀) (sgQ twist))
  simp only [link, split, wedge, ht, hu, Tip, tick_and]
  ring

variable {x y : P} {M : Type*} [AddCommGroup M]
variable {F : SG → M} {m : M}

/-- Signed triangle sum with invariant potentials, normalized to be
0 at x and m at y (when either is at the third vertex). -/
private theorem triangle_sum (h : x ≠ y) (ha : Apart x y)
    (tw : ∀ γ, F (twist * γ) = F γ)
    (atx : ∀ γ, sgQ γ • x = o₁ → F γ = 0)
    (aty : ∀ γ, sgQ γ • y = o₁ → F γ = m) :
    Totals (fun γ => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ • F γ) ((2 : ℤ) • m) := by
  have hw := Totals.of_finite
    (f := fun γ => wedge (sgQ γ • x) (sgQ γ • y) • F γ)
    ((finite_links x y o₀ ∞).subset fun γ hg =>
      wedge_support (fun e => hg (by dsimp only; rw [e, zero_smul])))
  have hc := hw.sub (hw.equiv (Equiv.mulLeft twist))
  rw [sub_self] at hc
  have hend :
      Totals (fun γ => tick (Tip (sgQ γ • x) (sgQ γ • y)) • m) ((2 : ℤ) • m) :=
    (tip_totals h ha).map (zmultiplesHom M m)
  have total := hc.add hend
  rw [zero_add] at total
  apply total.congr
  intro γ
  rw [Equiv.coe_mulLeft, tw, map_mul, mul_smul, mul_smul]
  have hx : tick (Tip (sgQ γ • y) (sgQ γ • x)) • F γ = 0 := by
    by_cases e : Tip (sgQ γ • y) (sgQ γ • x)
    · rw [atx γ e.2, smul_zero]
    · rw [tick_not e, zero_smul]
  have hy : tick (Tip (sgQ γ • x) (sgQ γ • y)) • F γ =
      tick (Tip (sgQ γ • x) (sgQ γ • y)) • m := by
    by_cases e : Tip (sgQ γ • x) (sgQ γ • y)
    · rw [aty γ e.2]
    · rw [tick_not e, zero_smul, zero_smul]
  rw [cocycle, sub_smul, hx, sub_zero, add_smul, hy, sub_smul]

/-- Interchanges positive and negative triangles (along 0→∞). -/
def tumble : SG := ⟨!![0,-1;1,0], by simp⟩

@[simp] theorem tumble_infty : sgQ tumble • (∞ : P) = o₀ := by
  simp [QG.smul_infty, tumble]

@[simp] theorem tumble_zero : sgQ tumble • o₀ = ∞ := by
  simp [QG.smul_zero, tumble]

@[simp] theorem tumble_neg : sgQ tumble • o₋ = o₁ := by
  simp [QG.smul_coe, tumble, ratio]

theorem tumble_link (x y : P) :
    link (sgQ tumble • x) (sgQ tumble • y) o₀ ∞ = -link x y o₀ ∞ := by
  rw [← link_right_swap, ← link_map (sgQ tumble) x, tumble_zero, tumble_infty]

/-- **Triangle cancellation.** A potential `F` associated to the pullback
of the positive triangle through γ, cyclically invariant, takes values
0 or `m` respectively whenever x or y is the third vertex. The sum of the
potential jumps across the edges between x and y is exactly `4 • m`.
No central invariance is required. -/
theorem cancel (h : x ≠ y) (ha : Apart x y)
    (tw : ∀ γ, F (twist * γ) = F γ)
    (atx : ∀ γ, sgQ γ • x = o₁ → F γ = 0)
    (aty : ∀ γ, sgQ γ • y = o₁ → F γ = m) :
    Totals (fun γ => link (sgQ γ • x) (sgQ γ • y) o₀ ∞ • (F γ - F (tumble * γ)))
      ((4 : ℤ) • m) := by
  have t := triangle_sum h ha tw atx aty
  apply (t.add (t.equiv (Equiv.mulLeft tumble))).via
  · intro γ
    rw [Equiv.coe_mulLeft, map_mul, mul_smul, mul_smul,
      tumble_link, neg_smul, ← sub_eq_add_neg, smul_sub]
  · rw [← add_smul]
    rfl

end OAI.NumberTheory.RankCircuits.XL.Cross
