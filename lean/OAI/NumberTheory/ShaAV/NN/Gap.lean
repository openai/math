module

public import OAI.NumberTheory.ShaAV.NN.Axes
public import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Filling gaps in one variable

For a finite-dimensional space `V` of one-variable series, satisfying
the recursion against the span of `1` and `X`, dimensions of powers
grow with some integer slope `L` up to bounded error. Thus a nonzero
series in `V ^ n` has order at most `L*n`, by counting orders attained
by products of that series and the variable.

It follows that `V ^ (n + O(1))` realizes every order up through `L*n`.
Moreover, a lower bound on `L` can be certified by finite-dimensional data.
-/

public section
noncomputable section
set_option autoImplicit false

namespace SAV.NN

variable {K : Type*} [Field K]

/-- Triangular criterion for a linear map onto a finite family of coefficients. -/
theorem surjective_of_triangular {M ι α : Type*} [AddCommGroup M] [Module K M]
    [Finite ι] [LinearOrder α] (φ : M →ₗ[K] (ι → K)) (d : ι → α)
    (h : ∀ i, ∃ x, φ x i ≠ 0 ∧ ∀ j, j ≠ i → d j ≤ d i → φ x j = 0) :
    Function.Surjective φ := by
  classical
  intro b
  letI := Fintype.ofFinite ι
  suffices hh : ∀ s : Finset ι, ∃ y, ∀ j ∈ s, φ y j = b j by
    obtain ⟨y, hy⟩ := hh Finset.univ
    exact ⟨y, funext fun j => hy j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0, by simp⟩
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image d hs
    obtain ⟨x, hx, hx'⟩ := h i
    obtain ⟨y, hy⟩ := ih _ (Finset.erase_ssubset hi)
    refine ⟨((b i - φ y i) / φ x i) • x + y, fun j hj => ?_⟩
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne j i with rfl | hne
    · rw [div_mul_cancel₀ _ hx, sub_add_cancel]
    · rw [hx' j hne (hmax j hj), mul_zero, zero_add]
      exact hy j (Finset.mem_erase.mpr ⟨hne, hj⟩)

open PowerSeries Module

variable {V : Submodule K K⟦X⟧}

private def jets (W : Submodule K K⟦X⟧) (m : ℕ) : W →ₗ[K] (Fin m → K) :=
  LinearMap.pi fun i => (coeff i.val).comp W.subtype

private theorem count_orders [Module.Finite K V] (m : ℕ)
    (h : ∀ j < m, ∃ f ∈ V, order f = ↑j) :
    m ≤ finrank K V := by
  have : Function.Surjective (jets V m) := by
    apply surjective_of_triangular _ Fin.val
    intro i
    obtain ⟨f, hf, ho⟩ := h i i.isLt
    rw [order_eq_nat] at ho
    exact ⟨⟨f, hf⟩, ho.1, fun j hne hle =>
      ho.2 _ (lt_of_le_of_ne hle (fun he => hne (Fin.ext he)))⟩
  simpa using LinearMap.finrank_le_finrank_of_surjective this

private theorem exists_high_order {m : ℕ} (hm : m < finrank K V) :
    ∃ (f : K⟦X⟧) (k : ℕ), f ∈ V ∧ order f = ↑k ∧ m ≤ k := by
  have hinj : ¬ Function.Injective (jets V m) := by
    intro h
    exact hm.not_ge (by simpa using LinearMap.finrank_le_finrank_of_injective h)
  rw [injective_iff_map_eq_zero] at hinj
  push Not at hinj
  obtain ⟨⟨f, hf⟩, h0, hne⟩ := hinj
  have ho := (coe_toNat_order (show f ≠ 0 from fun he => hne (Subtype.ext he))).symm
  refine ⟨f, _, hf, ho, ?_⟩
  rw [← ENat.coe_le_coe, ← ho]
  exact nat_le_order _ _ fun i hi => congrFun h0 ⟨i, hi⟩

private theorem finrank_axes_unit (n : ℕ) : finrank K ↥(axes Unit K ^ n) = n + 1 := by
  have hs (α : Unit →₀ ℕ) : Finsupp.single () α.degree = α := by
    have he : Finsupp.single () (α ()) = α := by ext; simp
    conv_lhs => arg 2; rw [← he]
    rw [Finsupp.degree_single, he]
  rw [finrank_axes_pow_eq_card, ← Nat.card_fin (n + 1)]
  exact Nat.card_congr {
    toFun α := ⟨α.val.degree, Nat.lt_succ_of_le α.property⟩
    invFun i := ⟨Finsupp.single () i.val,
      (Finsupp.degree_single _ _).le.trans (Nat.le_of_lt_succ i.isLt)⟩
    left_inv α := Subtype.ext (hs α.val)
    right_inv i := Fin.ext (Finsupp.degree_single _ _)
  }

variable {c L d : ℕ}

private theorem X_pow_mem (r : Rec (axes Unit K) V c) (n : ℕ) :
    X ^ n ∈ V ^ n :=
  V.pow_mem_pow (r.le (X_mem_axes ())) n

/-- Upper bound on finite orders, by counting orders in large powers. -/
private theorem order_bound (r : Rec (axes Unit K) V c)
    (hu : ∀ n : ℕ, finrank K ↥(V ^ n) ≤ L * (n + d))
    {n m : ℕ} {f : K⟦X⟧} (hf : f ∈ V ^ n) (ho : order f = ↑m) :
    m ≤ L * n := by
  by_contra! h
  have hm : 0 < m := Nat.zero_le _ |>.trans_lt h
  have hcount (k : ℕ) : k * m ≤ finrank K ↥(V ^ (n * k + m)) := by
    haveI := r.finite_pow (n * k + m)
    apply count_orders
    intro j hj
    refine ⟨f ^ (j / m) * X ^ (j % m), ?_, ?_⟩
    · rw [pow_add]
      refine Submodule.mul_mem_mul ?_ (r.mono (Nat.mod_lt j hm).le (X_pow_mem r _))
      apply r.mono (Nat.mul_le_mul_left n ((Nat.div_lt_iff_lt_mul hm).mpr hj).le)
      rw [pow_mul]
      exact Submodule.pow_mem_pow _ hf _
    · rw [order_mul, order_pow, order_X_pow, ho, nsmul_eq_mul, ← Nat.cast_mul,
        ← Nat.cast_add, Nat.div_add_mod']
  have hbad (k : ℕ) : k ≤ L * (m + d) := by
    have := ((Nat.mul_le_mul_left k h).trans (hcount k)).trans (hu _)
    rw [Nat.mul_succ, Nat.add_assoc, Nat.mul_add, ← Nat.mul_assoc L n,
      Nat.mul_comm k] at this
    exact Nat.le_of_add_le_add_left this
  exact Nat.not_succ_le_self _ (hbad (_ + 1))

/-- Fill every order up through `n*e`. The hypothesis `hw` witnesses that
the slope is at least `e`. -/
theorem fill_gap (r : Rec (axes Unit K) V c)
    {e N : ℕ} (hw : e * N + 1 < finrank K ↥(V ^ N) + N)
    {s : ℕ} (hs : finrank K ↥(V ^ c) * (c + 1) ≤ s)
    {n m : ℕ} (hm : m ≤ n * e) :
    ∃ f ∈ V ^ (n + s), order f = ↑m := by
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries Unit K)
  obtain ⟨L, g, hL, hg, hi, d, hu⟩ := r.exists_independent
  have upper (t : ℕ) : finrank K ↥(V ^ t) ≤ L * (t + (d + 1)) := by
    simpa only [finrank_axes_unit, Nat.add_assoc] using hu t
  have he : e ≤ L := by
    by_contra! h
    have := Nat.mul_le_mul_right N h
    rw [Nat.succ_mul] at this
    obtain ⟨f, k, hf, ho, hk⟩ :=
      exists_high_order (V := V ^ N) (m := L * N + 1) (by omega)
    exact Nat.not_succ_le_self _ (hk.trans (order_bound r upper hf ho))
  have hslack := (Nat.mul_le_mul_right _ (r.size_le hg hi)).trans hs
  rcases le_total m s with hms | hsm
  · exact ⟨_, r.mono (hms.trans (Nat.le_add_left s n)) (X_pow_mem r m), order_X_pow m⟩
  let t := m / L
  have hct : c ≤ t := by
    dsimp only [t]
    rw [Nat.le_div_iff_mul_le hL, Nat.mul_comm]
    exact ((Nat.mul_le_mul_left L (Nat.le_succ c)).trans hslack).trans hsm
  have htn : t ≤ n := Nat.div_le_of_le_mul
    (hm.trans ((Nat.mul_comm n e).le.trans (Nat.mul_le_mul_right n he)))
  have lower := r.lower hg hi (t - c)
  rw [finrank_axes_unit, Nat.sub_add_cancel hct] at lower
  have hrank : m - s < finrank K ↥(V ^ t) := by
    apply lt_of_lt_of_le _ lower
    rw [Nat.sub_lt_iff_lt_add hsm]
    apply lt_of_lt_of_le _ (Nat.add_le_add_left hslack _)
    rw [← Nat.mul_add]
    have : m < L * (t + 1) := by
      rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hL]
      exact Nat.lt_succ_self t
    exact this.trans_le (Nat.mul_le_mul_left L (by omega))
  obtain ⟨f, k, hf, ho, hk⟩ := exists_high_order hrank
  have hkm : k ≤ m := (order_bound r upper hf ho).trans (Nat.mul_div_le m L)
  refine ⟨f * X ^ (m - k), ?_, ?_⟩
  · rw [pow_add]
    exact Submodule.mul_mem_mul (r.mono htn hf)
      (r.mono (by omega) (X_pow_mem r (m - k)))
  · rw [order_mul, order_X_pow, ho, ← Nat.cast_add, Nat.add_sub_of_le hkm]

end SAV.NN
