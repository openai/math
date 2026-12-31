module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Normal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Discreteness and Boolean packing
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {K : Type} [Field K] [NumberField K]

private theorem small_zero {x : K} (hx : IsIntegral ℤ x) (ha : Arch x (-1)) : x = 0 := by
  by_contra hn
  have lt (σ : K →+* ℂ) : ‖σ x‖ < 1 :=
    lt_of_le_of_lt (ha σ) (by norm_num)
  have hi : Function.Injective (fun n : ℕ => x^n) := by
    let σ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
    have pos : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr hn)
    intro n m h
    exact (pow_right_strictAnti₀ pos (lt σ)).injective
      (by simpa using congrArg (fun t => ‖σ t‖) h)
  apply Set.infinite_range_of_injective hi
  apply (NumberField.Embeddings.finite_of_norm_le K ℂ 1).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨hx.pow n, fun σ => by simpa using pow_le_one₀ (norm_nonneg _) (lt σ).le (n := n)⟩

theorem not_error_one : ¬ Error (1 : K) (-2) := by
  rintro ⟨y, hy, h⟩
  have ha : Arch y 1 := by
    rw [← sub_sub_cancel 1 y]
    simpa using Bits.one.arch.sub (h.mono (by norm_num : (-2:ℝ) ≤ 0))
  have eq := small_zero hy (((arch_two_zpow _).mul ha).mono (by norm_num))
  have : y = 0 := (mul_eq_zero.mp eq).resolve_left (zpow_ne_zero _ (by norm_num))
  apply one_ne_zero (α := K)
  rw [this, sub_zero] at h
  exact small_zero isIntegral_one (h.mono (by norm_num))

open Filter

theorem of_right_zero {X} [Finite X] [Nonempty X]
    {x : Test X K} (h : Modular x 0) : x = 0 := by
  induction x using Test.ind with
  | @h α _ A t =>
    rw [Test.mk_eq_zero]
    funext a
    change t a = 0
    by_contra hn
    let u := (t a)⁻¹ • t
    have ea : u a = 1 := inv_mul_cancel₀ hn
    let B : Format X Empty := .triv
    have r : Relation A u B 0 :=
      (trans (of_restricts (scale_restricts A t (t a)⁻¹)) h) rfl (Test.mk_zero B).symm
    obtain ⟨_, _, e⟩ := r 2 (by norm_num) 1 (by norm_num)
    obtain ⟨n, hn, ι, _, g, _, _, err⟩ := ((eventually_ge_atTop 1).and e).exists
    have : IsEmpty (Fin n → Empty) := ⟨fun f => (f ⟨0, hn⟩).elim⟩
    apply not_error_one (K := K)
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa [Gates.apply, tpow, tpi, ea, finsum_eq_sum_of_fintype] using
      (err (fun _ => a)).mono (show _ ≤ -2 by linarith)

/-- The Boolean packing estimate we use on a flattening. Think of an
approximate factorization of identity on ι, through a Boolean matrix p. -/
theorem pack {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p q : ι → κ → K) (hp : ∀ i k, p i k = 0 ∨ p i k = 1)
    {d b : ℝ} (hb : 0 ≤ b) (size : Fits ι b) (le : b+d ≤ -3)
    (err : ∀ i j, Error ((if i=j then 1 else 0) - ∑ k, p i k * q j k) d) :
    (Nat.card ι : ℝ) ≤ (b+1) * Nat.card κ := by
  classical
  let M := Fin (Fintype.card ι + 1)
  let code (s : Finset ι) (k : κ) : M :=
    ⟨(s.filter (fun i => p i k = 1)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have rep (s : Finset ι) (k : κ) : ∑ i ∈ s, p i k = (code s k).val := by
    dsimp [code]
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hp i k with h|h <;> simp [h]
  have sum (s : Finset ι) (j : ι) :
      Error ((if j ∈ s then 1 else 0) - ∑ k, ((code s k).val : K) * q j k) (-3) := by
    have sz := (Nat.cast_le.mpr (Finset.card_le_univ s)).trans (fits_iff.mp size)
    have e := Error.sum_const (fun i _ => err i j) sz
    rw [Finset.sum_sub_distrib, Finset.sum_comm] at e
    simpa [← Finset.sum_mul, rep] using e.mono le
  have sub (s t) (eq : code s = code t) : s ⊆ t := by
    intro j hs
    by_contra ht
    apply not_error_one (K := K)
    convert (sum s j).sub (sum t j) using 1
    · rw [ite_eq_left hs, ite_eq_right ht, eq]; ring
    · norm_num
  have inj : Function.Injective code :=
    fun s t e => le_antisymm (sub s t e) (sub t s e.symm)
  have fit : Fits M (b+1) := by
    unfold Fits M
    rw [Nat.card_fin, Nat.cast_add, Nat.cast_one, Real.rpow_add (by norm_num), Real.rpow_one]
    linarith [fits_iff.mp size, Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hb]
  have count := fits_iff.mp ((fit.arrow κ).of_card_le (Nat.card_le_card_of_injective _ inj))
  rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.rpow_le_rpow_left_iff (by norm_num)] at count
  rwa [Nat.card_eq_fintype_card (α := ι)]

variable {X α β : Type} [Fintype X] [Finite β]
  {A : Format X α} {B : Format X β} {t : α → K} {u : β → K}

private theorem SoftRank.pack_diag {ι : Type} [Fintype ι] [DecidableEq ι] {d b r : ℝ}
    (h : SoftRank A t B u d r)
    (a : ι → ι → α) (diag : ∀ i j, t (a i j) = if i=j then 1 else 0)
    (x : X) (left : ∀ i j k, A.eqAt x (a i j) (a i k))
    (right : ∀ y, y ≠ x → ∀ i j k, A.eqAt y (a i j) (a k j))
    (hb : 0 ≤ b) (size : Fits ι b) (le : b+d ≤ -3) :
    (Nat.card ι : ℝ) ≤ (b+1) * ((2 : ℝ)^r * Nat.card β) := by
  classical
  let := Fintype.ofFinite β
  obtain ⟨_, ⟨I, _, g, z, hf, hg, rfl⟩, err⟩ := h
  let P (i) (k : I × β) := g k.1 x (a i i) k.2
  let Q (j) (k : I × β) :=
    (∏ y ∈ Finset.univ.erase x, g k.1 y (a j j) k.2) * u k.2 * z k.1
  refine le_trans (pack P Q (fun _ _ => hg ..) hb size le ?_) ?_
  · intro i j
    have eq :
        (∑ k, z k • (g k).apply u) (a i j) = ∑ k, P i k * Q j k := by
      simp only [Finset.sum_apply, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, Gates.apply,
        finsum_eq_sum_of_fintype, Finset.mul_sum, P, Q, Gates.coeff, finprod_eq_prod_of_fintype]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
        (g k).respects (left i j i) (B.eqAt_refl x b),
        Finset.prod_congr (s₁ := Finset.univ.erase x) rfl (fun y hy =>
          (g k).respects (right y (Finset.mem_erase.mp hy).1 i j j) (B.eqAt_refl y b))]
      ring
    rw [← diag, ← eq]
    exact err _
  · rw [Nat.card_prod, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)

theorem reflect {X : Type} [Finite X] [Nontrivial X] {m n : ℕ}
    (h : Modular (m : Test X K) n) : m ≤ n := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let s := Finset.univ.erase x
  have hs : s.Nonempty := ⟨y, by simpa [s] using Ne.symm hxy⟩
  let A : Format X (Fin m × Fin m) :=
    (Format.single x).prod (Format.diag s hs)
  let t : Fin m × Fin m → K := fun p => if p.1 = p.2 then 1 else 0
  have demand : (m : Test X K) = Test.mk A t := by
    rw [Test.cast_def Finset.univ Finset.univ_nonempty Finset.mem_univ m]
    refine Test.pad (fun i => (i, i)) ⟨?_, ?_, ?_⟩
    · intro z i j
      by_cases e : z = x <;> simp [A, s, e]
    · intro i; simp [t]
    · rintro ⟨i, j⟩ off
      have : i ≠ j := by rintro rfl; exact off ⟨i, rfl⟩
      simp [t, this]
  obtain ⟨b, hb, size⟩ := exists_fits (Fin m)
  have bound (ε : ℝ) (hε : 0 < ε) :
      (m : ℝ) ≤ 2^ε * (2^ε * n) := by
    have r := h demand (Test.cast_def Finset.univ Finset.univ_nonempty Finset.mem_univ n)
    obtain ⟨l, hl, slack, hl1⟩ :=
      ((r.soft (b+3) (by positivity) ε hε).and
        ((slack_affine hε hb zero_le_one 1).and (eventually_ge_atTop 1))).exists
    let a (i j : Fin l → Fin m) (k : Fin l) := (i k, j k)
    have diag (i j) : tpow t l (a i j) = if i=j then 1 else 0 := by
      simp only [tpow, tpi, finprod_eq_prod_of_fintype, t, a]
      split
      · next e => simp [e]
      · next e =>
          obtain ⟨k, hk⟩ := Function.ne_iff.mp e
          exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have est := hl.pack_diag a diag x
      (by simp [A, s, a])
      (by intro z hz; simp [A, s, a, hz])
      (by positivity) (size.pow l) (by linarith)
    simp only [Nat.card_fun, Nat.card_fin, Nat.cast_pow] at est
    apply le_of_pow_le_pow_left₀ (n := l) (by positivity) (by positivity)
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    exact est.trans (mul_le_mul_of_nonneg_right (by simpa using slack) (by positivity))
  have cont : ContinuousAt (fun ε : ℝ => 2^ε * (2^ε * n : ℝ)) 0 := by
    fun_prop (disch := positivity)
  have last := ge_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall bound)
  simpa using last

end OAI.NumberTheory.Langlands.Tensor.Modular
