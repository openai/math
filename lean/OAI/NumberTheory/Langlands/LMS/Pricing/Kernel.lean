module

public import OAI.NumberTheory.Langlands.LMS.Pricing.PriceSum

/-!
# Pricing kernels on LMS

A lower charge additive on tensor products (both arguments), with a
Lipschitz estimate. For a directed family, price using the joint charge
floor. Recover the price also by `shadow` witnesses starting from the
floor using **one** charge with a quadratic penalty. The latter witnesses
are robust to metric errors, even when repeatedly tensored.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

variable {C : Ac} [Tensor C] [Rows C]

/-- Charges, using split test points as witnesses. -/
structure Kernel (S : LMS C) where
  fee {A} : S A → S A → ℝ
  zero {A} (x : S A) : fee x 0 = 0
  mul {A B} (x : S A) (y : S B) {m n} (hm : S.Split m) (hn : S.Split n) :
    fee (S.mul x y) (S.mul m n) = fee x m + fee y n
  act {A B} (e : Row.Iso A B) (x : S A) {m} (hm : S.Split m) :
    fee (S.act e x) (S.act e m) = fee x m
  L : ℝ
  lip {A} (x y : S A) {m} (hm : S.Split m) :
    fee x m - fee y m ≤ L * dist x y * spread m

variable {S : LMS C} [Geometry S]
  {A B : Row C} {r ε : ℝ} {u v : S.Orbit}

namespace Kernel

instance : LE (Kernel S) :=
  ⟨fun k l => ∀ {A} (x : S A) {m}, S.Split m → k.fee x m ≤ l.fee x m⟩

variable (k : Kernel S)

/-- Penalized floor. -/
def pen (ε : ℝ) : Floor S.Orbit where
  has u r := ∃ A, ∃ x m : S A, S.orbit x = u ∧ S.Split m ∧
    r + ε * spread m ^ 2 ≤ k.fee x m
  zero u := by
    cases u with | mk x =>
    exact ⟨_, x, 0, rfl, .zero _, by simp [Geometry.spread_zero, k.zero]⟩
  mul := by
    rintro _ _ _ _ ⟨_, x, m, rfl, hm, hx⟩ ⟨_, y, n, rfl, hn, hy⟩
    refine ⟨_, _, _, S.orbit_mul x y, Geometry.split_mul hm hn, ?_⟩
    rw [k.mul x y hm hn, Geometry.spread_mul hm hn, mul_add, add_add_add_comm]
    exact add_le_add hx hy

theorem pen_iff {x : S A} :
    (k.pen ε).has (S.orbit x) r ↔
      ∃ m, S.Split m ∧ r + ε * spread m ^ 2 ≤ k.fee x m := by
  constructor
  · rintro ⟨_, y, m, h, hm, hx⟩
    obtain ⟨e, rfl⟩ := S.orbit_eq_iff.mp h
    exact ⟨_, hm.act e, by rwa [spread_act, k.act e y hm]⟩
  · rintro ⟨m, hm, hx⟩
    exact ⟨_, x, m, rfl, hm, hx⟩

theorem pen_mono {k l : Kernel S} (h : k ≤ l) {ε' : ℝ} (he : ε' ≤ ε) :
    (k.pen ε).has ≤ (l.pen ε').has := by
  rintro _ r ⟨_, x, m, rfl, hm, hx⟩
  exact ⟨_, _, _, rfl, hm, le_trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (sq_nonneg _)))
    (hx.trans (h x hm))⟩

/-- Positive penalty is affordable after strictly lowering a claim. -/
theorem pen_pos {s : ℝ} (hs : s < r) (hu : (k.pen 0).has u r) :
    ∃ ε, 0 < ε ∧ (k.pen ε).has u s := by
  obtain ⟨_, x, m, rfl, hm, hx⟩ := hu
  let d := spread m ^ 2 + 1
  have hd : 0 < d := by unfold d; positivity
  have he := div_pos (sub_pos.mpr hs) hd
  refine ⟨_, he, _, x, m, rfl, hm, ?_⟩
  have eq : (r - s) / d * (spread m ^ 2 + 1) = r - s := div_mul_cancel₀ _ hd.ne'
  linarith only [eq, hx, he]

def cost (ε : ℝ) := (k.L / 2) ^ 2 / ε

omit [Geometry S] in
theorem cost_nonneg (he : 0 < ε) : 0 ≤ k.cost ε := by unfold cost; positivity

omit [Geometry S] in
private theorem young (he : 0 < ε) (d p : ℝ) :
    k.L * d * p ≤ ε * p ^ 2 + k.cost ε * d ^ 2 := by
  have h : ε * k.cost ε = (k.L / 2) ^ 2 := mul_div_cancel₀ _ he.ne'
  rw [← mul_le_mul_iff_right₀ he, mul_add, ← mul_assoc ε (k.cost ε), h]
  linarith only [sq_nonneg (ε * p - k.L / 2 * d)]

/-- Penalty protects against metric error, even with a spectator. -/
theorem pen_transfer (he : 0 < ε) {c} (h : Near u v c) {w}
    (hu : (k.pen ε).has (u * w) r) :
    (k.pen 0).has (v * w) (r - k.cost ε * c) := by
  obtain ⟨_, x, y, rfl, rfl, hp, rfl⟩ := h
  cases w with | mk z =>
  rw [← S.orbit_mul, k.pen_iff] at hu ⊢
  obtain ⟨m, hm, hu⟩ := hu
  refine ⟨m, hm, ?_⟩
  have le := (k.lip (S.mul x z) (S.mul y z) hm).trans (k.young he _ _)
  rw [Geometry.dist_mul hp, dist_self] at le
  linarith only [le, hu]

end Kernel

variable {I : Type*}

/-- Directed family of kernels. -/
structure Range (S : LMS C) (I : Type*) where
  k : I → Kernel S
  nonempty : Nonempty I
  directed : Directed (· ≤ ·) k

namespace Range

variable (R : Range S I)

def joint : Floor S.Orbit where
  has u r := ∃ i, ((R.k i).pen 0).has u r
  zero u := R.nonempty.elim fun i => ⟨i, ((R.k i).pen 0).zero u⟩
  mul := by
    rintro _ _ _ _ ⟨i, hx⟩ ⟨j, hy⟩
    obtain ⟨l, hi, hj⟩ := R.directed i j
    exact ⟨l, ((R.k l).pen 0).mul
      (Kernel.pen_mono hi le_rfl _ _ hx) (Kernel.pen_mono hj le_rfl _ _ hy)⟩

theorem joint_iff {x : S A} :
    R.joint.has (S.orbit x) r ↔ ∃ i m, S.Split m ∧ r ≤ (R.k i).fee x m := by
  simp only [joint, Kernel.pen_iff, zero_mul, add_zero]

/-- A maximal price model, split tests free. -/
structure Model where
  Q : Book R.joint
  split {A : Row C} (m : S A) : S.Split m → Q.cap (S.orbit m) 0

theorem exists_model
    (cap : ∀ {A}, S A → ℝ → Prop)
    (split : ∀ {A} (m : S A), S.Split m → cap m 0)
    (mul : ∀ {A B} (x : S A) (y : S B) (r s : ℝ), cap x r → cap y s → cap (S.mul x y) (r + s))
    (safe : ∀ {A} (x : S A) (r), cap x r → ∀ (i) (m), S.Split m → (R.k i).fee x m ≤ r) :
    ∃ M : R.Model, ∀ {A} (x : S A) (r), cap x r → M.Q.price (S.orbit x) ≤ r := by
  let prop u r := ∃ A, ∃ x : S A, S.orbit x = u ∧ cap x r
  have good : Safe R.joint prop := by
    refine ⟨⟨_, _, rfl, split _ (.zero 1)⟩, ?_, ?_⟩
    · rintro _ _ _ _ ⟨_, x, rfl, hx⟩ ⟨_, y, rfl, hy⟩
      exact ⟨_, _, S.orbit_mul x y, mul _ _ _ _ hx hy⟩
    · rintro _ _ _ h ⟨_, x, rfl, hx⟩
      obtain ⟨i, m, hm, le⟩ := R.joint_iff.mp h
      exact le.trans (safe _ _ hx i m hm)
  obtain ⟨Q, le⟩ := good.extend
  refine ⟨⟨Q, fun m hm => le _ _ ⟨_, _, rfl, split m hm⟩⟩, ?_⟩
  exact fun x r hx => Q.price_le.mpr (le _ _ ⟨_, _, rfl, hx⟩)

namespace Model

variable {R} (M : R.Model)

/-- Shadow witnesses starting from a penalized floor. -/
abbrev cert (i : I) (ε : ℝ) := M.Q.shadow ((R.k i).pen ε)

theorem get_cert (h : (r : EReal) < M.Q.price u) :
    ∃ i ε, 0 < ε ∧ (M.cert i ε).has u r := by
  obtain ⟨s, ⟨n, hn, z, c, hz, i, hx⟩, hs⟩ := M.Q.exists_shadow h
  have lt : n * r + c < n * s + c :=
    add_lt_add_left (mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hs)
      (by exact_mod_cast hn)) c
  obtain ⟨ε, he, hx'⟩ := (R.k i).pen_pos lt hx
  exact ⟨i, ε, he, n, hn, z, c, hz, hx'⟩

theorem bound_cert {i} {c} (he : 0 < ε)
    (hu : (M.cert i ε).has u r) (h : Near u v c) :
    ↑(r - (R.k i).cost ε * c) ≤ M.Q.price v := by
  obtain ⟨n, hn, z, b, hz, hx⟩ := hu
  refine M.Q.shadow_le ⟨n, hn, z, b, hz, i, ?_⟩
  convert (R.k i).pen_transfer he (h.pow n) hx using 1
  ring

theorem certificates : M.Q.Certificates Near := by
  intro x y a b hx hy
  obtain ⟨i, ε, he, hx⟩ := M.get_cert hx
  obtain ⟨j, δ, hd, hy⟩ := M.get_cert hy
  obtain ⟨l, hi, hj⟩ := R.directed i j
  exact ⟨M.cert l (min ε δ), (R.k l).cost (min ε δ),
    M.Q.shadow_mono (Kernel.pen_mono hi (min_le_left ..)) _ _ hx,
    M.Q.shadow_mono (Kernel.pen_mono hj (min_le_right ..)) _ _ hy,
    fun _ _ _ _ h hu => M.bound_cert (lt_min he hd) hu h⟩

def price (x : S A) := M.Q.price (S.orbit x)

theorem nonneg (x : S A) : 0 ≤ M.price x := M.Q.price_nonneg _

theorem ne_bot (x : S A) : M.price x ≠ ⊥ := M.Q.price_ne_bot _

theorem fee_le (i : I) (x : S A) {m} (hm : S.Split m) :
    ↑((R.k i).fee x m) ≤ M.price x :=
  M.Q.shadow_le (M.Q.shadow_self (R.joint_iff.mpr ⟨i, m, hm, le_rfl⟩))

theorem price_act (e : A.Iso B) (x : S A) : M.price (S.act e x) = M.price x := by
  rw [price, S.orbit_act]; rfl

theorem price_mul (x : S A) (y : S B) :
    M.price (S.mul x y) = M.price x + M.price y := by
  unfold price
  rw [S.orbit_mul, M.Q.price_mul]

theorem price_split {m : S A} (hm : S.Split m) : M.price m = 0 :=
  le_antisymm (by rw [← EReal.coe_zero]; exact M.Q.price_le.mpr (M.split m hm)) (M.nonneg m)

theorem price_shift (x : S A) (t : ℝ) : M.price (shift x t) = M.price x := by
  conv_lhs => rw [← S.act_oneMul x, ← S.act_shift, ← S.shift_mul]
  rw [M.price_act, M.price_mul, M.price_split (.shift (.zero 1) t), zero_add]

theorem price_sum {x : S A} {y : S B} (h : A.Same B) (hx : Det x) (hy : Det y) :
    M.price (S.sum h x y) = ↑(p h) * M.price x + ↑(q h) * M.price y :=
  M.Q.price_sum M.certificates (fun _ => M.price_split) h hx hy

end Model
end Range

end OAI.NumberTheory.Langlands.LMS.Pricing
