module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Revenue
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Switch

/-!
# A hall with a near row and a far row

Geometry for the 2×2 connector inequality. Keep two left sheet options
at L, with bounds on pair revenue against right options at B (cheap)
and at R (dear; B ⊆ R). Compare results with both right options brought
near, i.e., moved some distance d to the left. Prices use wire-adjusted
`rev`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Bose Tensor Thread

/-! ## Geometry -/

theorem Switch.scale {w u p δ a b c x : ℝ} (h : Switch w u p δ a b c x)
    {s : ℝ} (hs : s ≠ 0) :
    Switch (s*w) (s*u) (s*p) (s*δ) (s*a) (s*b) (s*c) (s*x) := by
  intro z t n hn
  obtain ⟨z, rfl⟩ : ∃ z', z = s*z' := ⟨z/s, by field_simp⟩
  obtain ⟨t, rfl⟩ : ∃ t', t = s*t' := ⟨t/s, by field_simp⟩
  simpa only [← mul_sub, ← mul_neg, mul_div_mul_left _ _ hs] using h z t n hn

open scoped Classical

structure Hall where
  L : Finset Space
  B : Finset Space
  R : Finset Space
  d : ℝ
  neL : L.Nonempty
  neR : R.Nonempty
  sub : B ⊆ R
  nonneg : 0 ≤ d

namespace Hall

variable (H : Hall)

def pull (s : Finset Space) : Finset Space := s.image (pt (-H.d) 0 + ·)
def far : ℝ := meanWidth (H.L ∪ H.R)
def near : ℝ := meanWidth (H.L ∪ H.pull H.R)
def cheap : ℝ := meanWidth (H.L ∪ H.pull H.B)

structure Fits : Prop where
  pos : 0 < H.cheap
  small : H.cheap ≤ H.near
  large : H.near ≤ H.far

variable {K : Type} [Field K]

inductive Seats (p : Price Space K) (δ a b c c' x : ℝ) : Prop where
  | mk {I : Type} [Fintype I] [Nonempty I] {l l' r r' : Sheet Space (I → K)}
      (hl : l.support ⊆ H.L) (hl' : l'.support ⊆ H.L)
      (hr : r.support ⊆ H.B) (hr' : r'.support ⊆ H.R)
      (hf : ↑(-δ) ≤ rev p 0 l r)
      (ha : rev p 0 l r' ≤ a)
      (hx : ↑x ≤ rev p 0 l' r')
      (hn : rev p H.d l r ≤ δ)
      (hb : rev p H.d l' r ≤ b)
      (hc : rev p H.d l r' ≤ c)
      (hc' : rev p H.d l' r' ≤ c')

variable [SheetAPI] {p : Price Space K} {τ} (hp : p.Law τ) {δ a b c c' x : ℝ} {H}
include hp

lemma Seats.add {δ₂ a₂ b₂ c₂ c₂' x₂ : ℝ}
    (h : H.Seats p δ a b c c' x) (k : H.Seats p δ₂ a₂ b₂ c₂ c₂' x₂) :
    H.Seats p (δ+δ₂) (a+a₂) (b+b₂) (c+c₂) (c'+c₂') (x+x₂) := by
  obtain ⟨hl, hl', hr, hr', f, ha, hx, n, hb, hc, hc'⟩ := h
  obtain ⟨kl, kl', kr, kr', f', ka, kx, n', kb, kc, kc'⟩ := k
  apply Seats.mk (support_outer hl kl) (support_outer hl' kl')
    (support_outer hr kr) (support_outer hr' kr')
  all_goals simp only [Rev.prod hp, neg_add, EReal.coe_add]
  all_goals apply add_le_add <;> assumption

lemma Seats.pow (h : H.Seats p δ a b c c' x) {n : ℕ} (hn : n ≠ 0) :
    H.Seats p (n*δ) (n*a) (n*b) (n*c) (n*c') (n*x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ]
    simp only [add_mul, one_mul]
    exact ih.add hp h

lemma Seats.shift (h : H.Seats p δ a b c c' x) (z t : ℝ) :
    H.Seats p δ (a-t) (b-z) (c-t) (c'-z-t) (x-z-t) := by
  obtain @⟨I, _, _, l, l', r, r', hl, hl', hr, hr', f, ha, hx, n, hb, hc, hc'⟩ := h
  have gl : (l'.shift (-z)).support ⊆ H.L := by simpa
  have gr : (r'.shift (-t)).support ⊆ H.R := by simpa
  apply Seats.mk hl gl hr gr f
  · rw [Rev.shift_right hp, sub_eq_add_neg, EReal.coe_add]
    gcongr
  · rw [Rev.shift_right hp, Rev.shift_left hp]
    simp only [sub_eq_add_neg, EReal.coe_add]
    gcongr
  · exact n
  · rw [Rev.shift_left hp, sub_eq_add_neg, EReal.coe_add]
    gcongr
  · rw [Rev.shift_right hp, sub_eq_add_neg, EReal.coe_add]
    gcongr
  · rw [Rev.shift_right hp, Rev.shift_left hp]
    simp only [sub_eq_add_neg, EReal.coe_add]
    gcongr

open Real

lemma switch_of_pointwise
    (point : ∀ {δ a b c c' x : ℝ}, 0 ≤ δ → H.Seats p δ a b c c' x →
      exp (-δ / H.far) + exp (x / H.far) ≤
        exp (δ / H.cheap) + exp (b / H.cheap) + exp (c / H.near) +
          exp (c' / H.near) + exp (a / H.far))
    (hδ : 0 ≤ δ) (h : H.Seats p δ a b c c x) :
    Switch H.far H.near H.cheap δ a b c x := by
  intro z t n hn
  have g := (h.shift hp z t).pow hp hn
  have r := point (mul_nonneg (Nat.cast_nonneg n) hδ) g
  rw [← mul_neg] at r
  simpa only [mul_div_assoc, exp_nat_mul] using r

end Hall

class SeatsAPI : Prop where
  switch {H : Hall} {K : Type} [Field K] {p : Price Space K} {τ} {δ a b c x : ℝ}
    (hp : p.MetricLaw τ) (hs : τ.side = 0) (fits : H.Fits) (hδ : 0 ≤ δ)
    (h : H.Seats p δ a b c c x) : Switch H.far H.near H.cheap δ a b c x

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
