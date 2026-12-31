module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic
public import OAI.NumberTheory.Langlands.Tensor.Modular.Proxy

/-!
# Modular comparison by ordinary proxies
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

open Filter

variable {X Y α β K : Type} [Field K] [NumberField K]
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- High powers admit proxies with arbitrarily high precision and
small overhead rate, with linear bit cost. -/
def ProxyRate (x y : Test X K) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 ≤ b ∧
    ∀ᶠ n : ℕ in atTop, Proxy (x^n) (y^n) (-c*n) (b*n) (ε*n)

section Transfer

variable [Finite α] {A : Format X α} {A' : Format Y α} {t : α → K}

private theorem approx_proxy [Finite β] {B : Format X β} {u : β → K} {y : Test Y K}
    {d b r c p : ℝ}
    (h : Approx A t B u d b r)
    (size : Fits β c) (bit : ∀ i, Bits (u i) p)
    (full : A.IsFull) (full' : A'.IsFull)
    (transfer : ∀ v, Test.Restricts .trivial (Test.mk B u) (Test.mk A v) →
      Test.Restricts .trivial y (Test.mk A' v)) :
    Proxy (Test.mk A' t) y d (r + (c+(Nat.card X * b + p))) r := by
  obtain ⟨ι, _, g, hf, hg, he⟩ := approx_iff.mp h
  refine ⟨α, inferInstance, A', t, ∑ i, (g i).apply u, rfl, he, fun a => ?_, ?_⟩
  · rw [Finset.sum_apply]
    exact Bits.sum (cost := fun _ => _) (fun i _ => (hg i).apply_bits size bit a)
      (hf.total _)
  · exact .sum full' (fun i => transfer _ ((g i).restricts full u)) hf

theorem transfer_proxy {y : Test X K} {z : Test Y K}
    (h : Modular (Test.mk A t) y) (full : A.IsFull) (full' : A'.IsFull)
    (transfer : ∀ n v, Test.Restricts .trivial (y^n) (Test.mk (A.pow n) v) →
      Test.Restricts .trivial (z^n) (Test.mk (A'.pow n) v)) :
    ProxyRate (Test.mk A' t) z := by
  obtain ⟨γ, _, C, _, u, eq, hint⟩ := integral_test y
  have h' := relation (((Equi.refl _).modular eq).mp h)
  obtain ⟨c, hc, size⟩ := exists_fits γ
  obtain ⟨p, hp, bit⟩ := exists_bits u hint
  intro d hd ε he
  obtain ⟨b, hb, e⟩ := h' d hd ε he
  refine ⟨ε + (c+(Nat.card X * b + p)), by positivity, ?_⟩
  filter_upwards [e] with n hn
  rw [← Test.mk_pow, add_mul, add_mul, add_mul, mul_assoc]
  apply approx_proxy hn (size.pow n) (bits_tpow bit n) (full.pow _) (full'.pow _)
  rw [Test.mk_pow]
  exact fun v h => transfer n v ((eq.pow n).fwd.trans h)

end Transfer

variable {x y : Test X K}

theorem proxy (h : Modular x y) : ProxyRate x y := by
  obtain ⟨α, _, A, full, t, rfl⟩ := x.exists_full
  exact transfer_proxy h full full fun _ _ => id

/-- For nonzero supply we can even work on subsequences of powers. -/
theorem of_frequent_proxy (ny : y ≠ 0)
    (freq : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ b : ℝ,
      ∃ᶠ n : ℕ in atTop, Proxy (x^n) (y^n) (-c*n) (b*n) (ε*n)) :
    Modular x y := by
  obtain ⟨α, _, A, full, t, rfl⟩ := x.exists_full
  obtain ⟨z, nz, iz, it⟩ := clear t
  obtain ⟨p, hp, bit⟩ := exists_bits (fun _ : Unit => z) (fun _ => iz)
  obtain ⟨β, _, B, fullB, u, eq, hint⟩ := integral_test y
  apply ((Equi.scale A t nz).modular eq).mpr
  apply Relation.modular _ full fullB
  apply SoftRate.relation _ hint
  apply Dynamic.powering (t := z • t) it hint (mt Test.mk_eq_zero.mpr (mt eq.zero_iff.mpr ny))
  intro c hc ε he
  obtain ⟨b, f⟩ := freq (c+p) (by positivity) (ε/2) (by positivity)
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (p+b))
  refine ⟨2, (f.and_eventually (large.and (eventually_gt_atTop 0))).mono ?_⟩
  rintro n ⟨hn, big, pos⟩
  change p+b ≤ (n : ℝ) at big
  rw [← Test.mk_pow] at hn
  obtain ⟨v, err, bits, hr⟩ := hn.get (full.pow n)
  rw [tpow_smul]
  refine ⟨z^n • v, fun i => ?_, fun i => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_sub]
    exact (((bit ()).pow n).mul_error (err i)).mono (le_of_eq (by ring))
  · exact (((bit ()).pow n).mul (bits i)).mono
      (by rw [sq, ← add_mul]; exact mul_le_mul_of_nonneg_right big (by positivity))
  · apply Saved.cheap _ (mul_lt_mul_of_pos_right (half_lt_self he) (by positivity))
    rw [Test.mk_pow]
    exact (hr.left (scale_restricts ..)).right (eq.pow n).bwd

theorem ProxyRate.modular (h : ProxyRate x y) : Modular x y := by
  by_cases ny : y ≠ 0
  · apply of_frequent_proxy ny
    intro c hc ε he
    obtain ⟨b, _, freq⟩ := h c hc ε he
    exact ⟨b, freq.frequently⟩
  · -- The proxy must itself be zero.
    obtain ⟨α, _, A, full, t, rfl⟩ := x.exists_full
    obtain ⟨β, _, B, fullB, u, rfl⟩ := y.exists_full
    apply Relation.modular _ full fullB
    intro c hc ε he
    obtain ⟨b, _, e⟩ := h c hc ε he
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [e, eventually_gt_atTop 0] with n hn pos
    rw [not_ne_iff.mp ny, zero_pow pos.ne', ← Test.mk_pow] at hn
    obtain ⟨v, err, _, s⟩ := hn.get (full.pow n)
    have eq := Test.mk_eq_zero.mp s.of_right_zero
    subst v
    exact approx_iff.mpr
      ⟨Empty, inferInstance, Empty.elim, .empty, fun i => i.elim, by simpa using err⟩

end OAI.NumberTheory.Langlands.Tensor.Modular
