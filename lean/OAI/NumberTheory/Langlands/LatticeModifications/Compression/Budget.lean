module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Accuracy

/-!
# Rapidly small errors on polynomial budgets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Filter Real

/-- Size bound `L`, tolerance `ε`. -/
structure Budget where
  L : ℝ
  ε : ℝ
  lower : 2 ≤ L
  positive : 0 < ε
  upper : ε ≤ 1

namespace Budget

variable (b : Budget)

lemma pos : 0 < b.L := by linarith [b.lower]
lemma one : 1 ≤ b.L := by linarith [b.lower]

/-- Sufficiently stringent polynomial accuracy. -/
def sharp : Filter Budget :=
  ⨅ n : ℕ, principal {b | b.ε ≤ (b.L ^ n)⁻¹}

lemma eventually_sharp (n : ℕ) : ∀ᶠ b in sharp, b.ε ≤ (b.L ^ n)⁻¹ :=
  mem_iInf_of_mem n (mem_principal_self _)

lemma exists_order {P : Budget → Prop} (h : ∀ᶠ b in sharp, P b) (k : ℕ) :
    ∃ n ≥ k, ∀ {L ε}, Accuracy n L ε → ∃ b : Budget, P b ∧ b.L = L ∧ b.ε = ε := by
  let s (n : ℕ) := {b : Budget | b.ε ≤ (b.L ^ n)⁻¹}
  have a : Antitone s := fun _ _ h b hb =>
    show b.ε ≤ _ from le_trans hb (inv_anti₀ (pow_pos b.pos _) (pow_le_pow_right₀ b.one h))
  obtain ⟨n, _, hn⟩ := (hasBasis_iInf_principal a.directed_ge).eventually_iff.mp h
  refine ⟨max n k, le_max_right .., fun {L ε} hb => ?_⟩
  have L1 : 1 ≤ L := by linarith [hb.two]
  have L0 : 0 < L := by linarith
  have hε : ε ≤ (L ^ max n k)⁻¹ := by
    rw [←one_div, le_div_iff₀ (by positivity)]
    exact hb.small
  have h1 : ε ≤ 1 := hε.trans (inv_le_one_of_one_le₀ (one_le_pow₀ L1))
  let b : Budget := ⟨L, ε, hb.two, hb.pos, h1⟩
  exact ⟨b, hn (a (le_max_left n k) (show b ∈ s _ from hε)), rfl, rfl⟩

structure Tame (f : Budget → ℝ) : Prop where
  nonneg : ∀ b, 0 ≤ f b
  grows : ∃ n : ℕ, ∀ᶠ b in sharp, f b ≤ b.L ^ n

structure Tiny (f : Budget → ℝ) : Prop where
  nonneg : ∀ b, 0 ≤ f b
  decays (n : ℕ) : ∀ᶠ b in sharp, f b ≤ (b.L ^ n)⁻¹

variable {f g : Budget → ℝ}

lemma Tame.const (c : ℝ) (hc : 0 ≤ c := by positivity) : Tame (fun _ => c) :=
  let ⟨n, hn⟩ := pow_unbounded_of_one_lt c (show (1 : ℝ) < 2 by norm_num)
  ⟨fun _ => hc, n, Eventually.of_forall fun b =>
    hn.le.trans (pow_le_pow_left₀ (by norm_num) b.lower _)⟩

lemma tame_pow (n : ℕ) : Tame (fun b => b.L ^ n) :=
  ⟨fun b => pow_nonneg b.pos.le _, n, Eventually.of_forall fun _ => le_rfl⟩

lemma tame_L : Tame L := by simpa using tame_pow 1

lemma tiny_ε : Tiny ε := ⟨fun b => b.positive.le, eventually_sharp⟩

lemma Tiny.tame (h : Tiny f) : Tame f :=
  ⟨h.nonneg, 0, by simpa using h.decays 0⟩

lemma Tame.add (h : Tame f) (k : Tame g) : Tame (fun b => f b + g b) := by
  obtain ⟨m, hm⟩ := h.grows
  obtain ⟨n, hn⟩ := k.grows
  refine ⟨fun b => add_nonneg (h.nonneg b) (k.nonneg b), max m n + 1, ?_⟩
  filter_upwards [hm, hn] with b x y
  rw [pow_succ]
  apply le_trans _ (mul_le_mul_of_nonneg_left b.lower (pow_nonneg b.pos.le _))
  rw [mul_two]
  exact add_le_add (x.trans (pow_le_pow_right₀ b.one (le_max_left ..)))
    (y.trans (pow_le_pow_right₀ b.one (le_max_right ..)))

lemma Tame.mul (h : Tame f) (k : Tame g) : Tame (fun b => f b * g b) := by
  obtain ⟨m, hm⟩ := h.grows
  obtain ⟨n, hn⟩ := k.grows
  refine ⟨fun b => mul_nonneg (h.nonneg b) (k.nonneg b), m + n, ?_⟩
  filter_upwards [hm, hn] with b x y
  rw [pow_add]
  exact mul_le_mul x y (k.nonneg b) (pow_nonneg b.pos.le _)

lemma Tiny.add (h : Tiny f) (k : Tiny g) : Tiny (fun b => f b + g b) := by
  refine ⟨fun b => add_nonneg (h.nonneg b) (k.nonneg b), fun n => ?_⟩
  filter_upwards [h.decays (n + 1), k.decays (n + 1)] with b x y
  have := b.pos
  apply (add_le_add x y).trans
  rw [pow_succ]
  field_simp
  linarith [b.lower]

lemma Tiny.mul_left (h : Tiny f) (k : Tame g) : Tiny (fun b => g b * f b) := by
  obtain ⟨m, hm⟩ := k.grows
  refine ⟨fun b => mul_nonneg (k.nonneg b) (h.nonneg b), fun n => ?_⟩
  filter_upwards [hm, h.decays (m + n)] with b y x
  have := b.pos
  apply (mul_le_mul y x (h.nonneg b) (pow_nonneg b.pos.le _)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

lemma Tiny.mul_right (h : Tiny f) (k : Tame g) : Tiny (fun b => f b * g b) := by
  simp_rw [mul_comm (f _)]; exact h.mul_left k

lemma Tiny.rpow (h : Tiny f) (p : ℝ) (hp : 0 < p := by positivity) :
    Tiny (fun b => f b ^ p) := by
  refine ⟨fun b => rpow_nonneg (h.nonneg b) _, fun n => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (n / p)
  filter_upwards [h.decays k] with b x
  apply (rpow_le_rpow (h.nonneg b) x hp.le).trans
  rw [inv_rpow (pow_nonneg b.pos.le _), ←rpow_natCast_mul b.pos.le]
  exact inv_anti₀ (pow_pos b.pos _) (by
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le b.one ((div_lt_iff₀ hp).mp hk).le)

lemma Tiny.sqrt (h : Tiny f) : Tiny (fun b => √(f b)) := by
  simp_rw [sqrt_eq_rpow]; exact h.rpow _

lemma Tiny.against (h : Tiny f) (c : ℝ) (hc : 0 < c := by positivity) :
    ∀ᶠ b in sharp, f b ≤ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c⁻¹ (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [h.decays n] with b x
  exact x.trans (by simpa using inv_anti₀ (by positivity) (hn.le.trans
    (pow_le_pow_left₀ (by norm_num) b.lower _)))

lemma Tiny.done (h : Tiny f) : ∀ᶠ b in sharp, f b ≤ b.L⁻¹ := by simpa using h.decays 1

lemma Tiny.const_mul (h : Tiny f) (c : ℝ) (hc : 0 ≤ c := by positivity) :
    Tiny (fun b => c * f b) :=
  h.mul_left (.const _ hc)

/-- Fourth root of tolerance. -/
def δ : ℝ := √√b.ε

lemma tiny_δ : Tiny δ := tiny_ε.sqrt.sqrt

lemma δ_pos : 0 < b.δ := sqrt_pos.2 (sqrt_pos.2 b.positive)

lemma δ_le : b.δ ≤ 1 := sqrt_le_one.2 (sqrt_le_one.2 b.upper)

lemma δ_four : b.δ ^ 4 = b.ε := by
  rw [show 4=2 * 2 from rfl, pow_mul, δ, sq_sqrt (sqrt_nonneg _), sq_sqrt b.positive.le]

lemma ε_le : b.ε ≤ b.δ := by
  conv_lhs => rw [←b.δ_four]
  exact pow_le_of_le_one b.δ_pos.le b.δ_le (by decide)

end Budget
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
