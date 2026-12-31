module

public import Mathlib.Data.EReal.Operations
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Maximal price caps on a monoid

A floor is a superadditive lower charge (represented as a multiplicative
family of witnesses, in real-price units). Price cap quotes closed under
products and covering the floor extend to a maximal such quote system.
At maximality, **shadow witnesses** for price lower bounds are available:
the floor for some power times a spectator exceeds the power price plus
a quoted spectator price. This yields an additive price (`Book.price`).

Shadows are also useful with the floor adjusted, while keeping the same
quotes; hence we introduce the two operations separately on floors,
`borrow` (a quoted spectator) and `root` (an unspecified positive power).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

variable {M : Type*} [CommMonoid M]

/-- Witnesses for a superadditive lower charge. -/
structure Floor (M : Type*) [CommMonoid M] where
  has : M → ℝ → Prop
  zero (x) : has x 0
  mul {x y r s} : has x r → has y s → has (x * y) (r + s)

variable {x y : M} {r s : ℝ}

namespace Floor

variable (f : Floor M)

theorem pow (h : f.has x r) (n : ℕ) : f.has (x ^ n) (n * r) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; apply f.zero
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact f.mul ih h

/-- Allow positive-power witnesses. -/
def root : Floor M where
  has x r := ∃ n : ℕ, 0 < n ∧ f.has (x ^ n) (n * r)
  zero x := ⟨1, Nat.one_pos, by rw [mul_zero]; apply f.zero⟩
  mul := by
    rintro x y r s ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    have hx' := f.pow hx m
    have hy' := f.pow hy n
    rw [← pow_mul, ← mul_assoc, mul_comm (m : ℝ)] at hx'
    rw [← pow_mul, ← mul_assoc, mul_comm m n] at hy'
    exact ⟨n * m, Nat.mul_pos hn hm,
      by rw [mul_pow, Nat.cast_mul, mul_add]; exact f.mul hx' hy'⟩

theorem root_self (h : f.has x r) : f.root.has x r :=
  ⟨1, Nat.one_pos, by rwa [pow_one, Nat.cast_one, one_mul]⟩

/-- If one factor can be changed with a fixed charge difference,
then so can a whole power. -/
theorem root_transfer (δ : ℝ)
    (h : ∀ u t, f.has (x * u) t → f.has (y * u) (t + δ))
    (hx : f.root.has x r) : f.root.has y (r + δ) := by
  have hn (n : ℕ) (u) (t) (hx : f.has (x ^ n * u) t) :
      f.has (y ^ n * u) (t + n * δ) := by
    induction n generalizing u t with
    | zero =>
      rw [pow_zero] at hx ⊢
      rwa [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      rw [pow_succ, mul_assoc] at hx
      have hy := ih _ _ hx
      rw [mul_left_comm] at hy
      rw [pow_succ', mul_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact h _ _ hy
  obtain ⟨n, hp, hx⟩ := hx
  have := hn n 1 _ (by rwa [mul_one])
  exact ⟨n, hp, by rw [mul_add]; rwa [mul_one] at this⟩

end Floor

/-- Admissible price cap quotes for a floor. -/
structure Safe (f : Floor M) (cap : M → ℝ → Prop) : Prop where
  one : cap 1 0
  mul {x y : M} {r s : ℝ} : cap x r → cap y s → cap (x * y) (r + s)
  le {x : M} {r s : ℝ} : f.has x r → cap x s → r ≤ s

/-- Maximal admissible quotes. -/
structure Book (f : Floor M) where
  cap : M → ℝ → Prop
  max : Maximal (Safe f) cap

theorem Safe.extend {f : Floor M} {cap} (h : Safe f cap) :
    ∃ q : Book f, cap ≤ q.cap := by
  suffices ∃ c, cap ≤ c ∧ Maximal (Safe f) c from
    let ⟨c, le, hc⟩ := this; ⟨⟨c, hc⟩, le⟩
  refine zorn_le_nonempty₀ {c | Safe f c} ?_ cap h
  intro s sub chain c hc
  have safe {a} (ha : a ∈ s) : Safe f a := sub ha
  refine ⟨fun x r => ∃ a ∈ s, a x r, ⟨⟨c, hc, (safe hc).one⟩, ?_, ?_⟩, ?_⟩
  · rintro x y r t ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    obtain ⟨d, hd, hle, hle'⟩ := chain.directedOn a ha b hb
    exact ⟨d, hd, (safe hd).mul (hle x r hx) (hle' y t hy)⟩
  · rintro x r t hx ⟨a, ha, hc⟩
    exact (safe ha).le hx hc
  · exact fun a ha _ _ hx => ⟨a, ha, hx⟩

namespace Book

variable {f : Floor M} (q : Book f)

theorem safe : Safe f q.cap := q.max.1

/-- Borrow a quoted spectator. -/
def borrow (g : Floor M) : Floor M where
  has x r := ∃ z c, q.cap z c ∧ g.has (x * z) (r + c)
  zero x := ⟨1, 0, q.safe.one, by rw [add_zero]; apply g.zero⟩
  mul := by
    rintro x y r s ⟨_, _, hz, hx⟩ ⟨_, _, hw, hy⟩
    exact ⟨_, _, q.safe.mul hz hw,
      by rw [mul_mul_mul_comm, add_add_add_comm]; exact g.mul hx hy⟩

abbrev shadow (g : Floor M) : Floor M := (q.borrow g).root

theorem shadow_self {g : Floor M} (h : g.has x r) : (q.shadow g).has x r :=
  (q.borrow g).root_self ⟨1, 0, q.safe.one, by rwa [mul_one, add_zero]⟩

theorem shadow_mono {g g' : Floor M} (h : g.has ≤ g'.has) :
    (q.shadow g).has ≤ (q.shadow g').has := by
  rintro x r ⟨n, hn, z, c, hz, hx⟩
  exact ⟨n, hn, z, c, hz, h _ _ hx⟩

theorem pow (h : q.cap x r) (n : ℕ) : q.cap (x ^ n) (n * r) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact q.safe.one
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact q.safe.mul ih h

theorem cap_iff : q.cap x s ↔ ∀ r, (q.shadow f).has x r → r ≤ s := by
  constructor
  · rintro hx r ⟨n, hn, z, c, hz, hr⟩
    have := q.safe.le hr (q.safe.mul (q.pow hx n) hz)
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    exact (mul_le_mul_iff_right₀ hp).mp (by linarith)
  · intro h
    let d (y : M) (t : ℝ) : Prop := ∃ n : ℕ, ∃ z c,
      q.cap z c ∧ y = x ^ n * z ∧ t = n * s + c
    have le : q.cap ≤ d := fun _ _ hy => ⟨0, _, _, hy, by simp, by simp⟩
    refine q.max.2 ?_ le _ _ ⟨1, _, _, q.safe.one, by simp, by simp⟩
    refine ⟨le _ _ q.safe.one, ?_, ?_⟩
    · rintro _ _ _ _ ⟨n, _, _, hz, rfl, rfl⟩ ⟨m, _, _, hw, rfl, rfl⟩
      refine ⟨n + m, _, _, q.safe.mul hz hw, ?_, ?_⟩
      · rw [pow_add, mul_mul_mul_comm]
      · rw [Nat.cast_add, add_mul, add_add_add_comm]
    · rintro _ r _ hr ⟨n, z, c, hz, rfl, rfl⟩
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [pow_zero, one_mul] at hr
        rw [Nat.cast_zero, zero_mul, zero_add]
        exact q.safe.le hr hz
      · have hp : (0 : ℝ) < n := by exact_mod_cast hn
        have hr' := h ((r - c) / n) ⟨n, hn, z, c, hz,
          by rwa [mul_div_cancel₀ _ hp.ne', sub_add_cancel]⟩
        rw [div_le_iff₀ hp] at hr'
        linarith

/-- Additive price recovered by shadow witnesses. -/
def price (x : M) : EReal := ⨆ r, ⨆ (_ : (q.shadow f).has x r), (r : EReal)

theorem shadow_le (h : (q.shadow f).has x r) : ↑r ≤ q.price x :=
  le_iSup₂_of_le r h le_rfl

theorem exists_shadow {a : EReal} (h : a < q.price x) :
    ∃ r : ℝ, (q.shadow f).has x r ∧ a < r := by
  simpa only [price, lt_iSup_iff, exists_prop] using h

theorem price_le : q.price x ≤ s ↔ q.cap x s := by
  simp only [price, iSup_le_iff, EReal.coe_le_coe_iff, q.cap_iff]

theorem price_nonneg (x : M) : 0 ≤ q.price x := by
  rw [← EReal.coe_zero]
  exact q.shadow_le ((q.shadow f).zero x)

theorem price_ne_bot (x : M) : q.price x ≠ ⊥ :=
  ne_of_gt <| lt_of_lt_of_le (by simp) (q.price_nonneg x)

theorem price_mul (x y : M) : q.price (x * y) = q.price x + q.price y := by
  apply le_antisymm
  · by_cases hx : q.price x = ⊤
    · rw [hx, EReal.top_add_of_ne_bot (q.price_ne_bot y)]; exact le_top
    by_cases hy : q.price y = ⊤
    · rw [hy, EReal.add_top_of_ne_bot (q.price_ne_bot x)]; exact le_top
    have hx' := EReal.coe_toReal hx (q.price_ne_bot x)
    have hy' := EReal.coe_toReal hy (q.price_ne_bot y)
    rw [← hx', ← hy', ← EReal.coe_add]
    exact q.price_le.mpr <| q.safe.mul (q.price_le.mp hx'.ge) (q.price_le.mp hy'.ge)
  · refine EReal.add_le_of_forall_lt fun a ha b hb => ?_
    obtain ⟨r, hr, har⟩ := q.exists_shadow ha
    obtain ⟨s, hs, hbs⟩ := q.exists_shadow hb
    refine (add_le_add har.le hbs.le).trans ?_
    rw [← EReal.coe_add]
    exact q.shadow_le ((q.shadow f).mul hr hs)

end Book

end OAI.NumberTheory.Langlands.LMS.Pricing
