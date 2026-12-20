module
public import OAI.NumberTheory.StrongArtin.Arithmetic.Local
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Analysis.Normed.Algebra.Ultra

/-!
# Valuation basics for nonarchimedean local fields

Notation:
* `F.O` integers
* `F.q` residue cardinality, `F.pi` chosen uniformizer
* `F.v` additive normalized valuation on nonzero elements
* `F.ball n` additive ball of depth `n : ℤ`
* `F.U n` unit group of depth `n : ℕ` (`F.U 0` all integral units)
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Function Set Topology ValuativeRel
open scoped WithZero

namespace OAI.NumberTheory.StrongArtin.Local
variable {p : Nat.Primes} (F : Local (.fin p))

instance : IsUltrametricDist (Spot.fin p).base :=
  (inferInstance : IsUltrametricDist ℚ_[p.val])
instance : IsUltrametricDist (Spot.fin p).bar :=
  .of_normedAlgebra (Spot.fin p).base
instance : IsUltrametricDist F :=
  .of_normedAlgebra (Spot.fin p).base


@[implicit_reducible]
def normRel (K : Type) [NormedField K] [IsUltrametricDist K] : ValuativeRel K where
  vle x y := ‖x‖ ≤ ‖y‖
  vle_total x y := le_total ..
  vle_trans h h' := h.trans h'
  vle_add h h' := (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')
  mul_vle_mul_left h z := by
    simpa only [norm_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg z)
  vle_mul_cancel {x y z} hz h := by
    rw [norm_mul, norm_mul] at h
    exact le_of_mul_le_mul_right h (by rw [norm_zero] at hz; exact not_le.mp hz)
  not_vle_one_zero := by simp
  vle_mul_comm {_ _} := by rw [mul_comm]

instance : ValuativeRel F := normRel F
instance : ValuativeRel (Spot.fin p).bar := normRel _

private theorem of_normRel (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :
    letI := normRel K; IsValuativeTopology K ∧ IsNontrivial K := by
  let := normRel K
  have hl (x y : K) : valuation K x < valuation K y ↔ ‖x‖ < ‖y‖ := by
    rw [← not_le, ← (valuation K).vle_iff_le]
    exact not_le
  constructor
  · refine IsValuativeTopology.of_zero ?_
    intro s
    rw [Metric.mem_nhds_iff]
    constructor
    · rintro ⟨r, hr, hs⟩
      obtain ⟨x, hx, hx'⟩ := NormedField.exists_norm_lt K hr
      exact ⟨Units.mk0 (valuation K x) ((map_ne_zero _).mpr (norm_pos_iff.mp hx)),
        fun y hy => hs (mem_ball_zero_iff.mpr (((hl y x).mp hy).trans hx'))⟩
    · rintro ⟨γ, hs⟩
      obtain ⟨x, he⟩ := valuation_surjective (K := K) γ.val
      rw [← he] at hs
      exact ⟨‖x‖, norm_pos_iff.mpr ((map_ne_zero (valuation K)).mp (he.symm ▸ γ.ne_zero)),
        fun y hy => hs ((hl y x).mpr (mem_ball_zero_iff.mp hy))⟩
  · obtain ⟨x, hx, hx'⟩ := NormedField.exists_norm_lt K one_pos
    exact ⟨valuation K x, (map_ne_zero _).mpr (norm_pos_iff.mp hx),
      ne_of_lt (by simpa using (hl x 1).mpr (by simpa))⟩

instance : IsValuativeTopology (Spot.fin p).bar := (of_normRel _).1
instance : IsNontrivial (Spot.fin p).bar := (of_normRel _).2

instance : IsNonarchimedeanLocalField F where
  toIsValuativeTopology := (of_normRel _).1
  toIsNontrivial := (of_normRel _).2

theorem valuation_le_iff {x y : F} :
    valuation F x ≤ valuation F y ↔ ‖x‖ ≤ ‖y‖ :=
  (valuation F).vle_iff_le.symm

abbrev O : Subring F := 𝒪[F]
abbrev k := 𝓀[F]
def q : ℕ := Nat.card F.k

theorem mem_O {x : F} : x ∈ F.O ↔ ‖x‖ ≤ 1 := by
  change valuation F x ≤ 1 ↔ _
  simpa only [map_one, norm_one] using F.valuation_le_iff (x := x) (y := 1)

theorem isCompact_O : IsCompact (F.O : Set F) :=
  isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace F.O)

theorem one_lt_q : 1 < F.q := Finite.one_lt_card
theorem q_pos : 0 < F.q := one_pos.trans F.one_lt_q

abbrev intIso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F

/-- Additive valuation, normalized to be surjective. -/
def v (x : Fˣ) : ℤ := -(F.intIso (valuation F (x : F))).log

@[simp] theorem v_one : F.v 1 = 0 := by simp [v]

@[simp] theorem v_mul (x y : Fˣ) : F.v (x * y) = F.v x + F.v y := by
  unfold v
  rw [Units.val_mul, map_mul, map_mul, WithZero.log_mul (by simp) (by simp)]
  omega


theorem v_le_v {x y : Fˣ} : F.v x ≤ F.v y ↔ ‖(y : F)‖ ≤ ‖(x : F)‖ := by
  rw [v, v, neg_le_neg_iff, WithZero.log_le_log (by simp) (by simp)]
  exact F.intIso.toOrderIso.le_iff_le.trans F.valuation_le_iff

theorem v_eq_v {x y : Fˣ} : F.v x = F.v y ↔ ‖(x : F)‖ = ‖(y : F)‖ := by
  rw [eq_comm, le_antisymm_iff, v_le_v, v_le_v, ← le_antisymm_iff]

theorem v_surjective : Surjective F.v := by
  intro n
  obtain ⟨x, hx⟩ := (F.intIso.surjective.comp valuation_surjective) (WithZero.exp (-n))
  change F.intIso (valuation F x) = _ at hx
  have h : x ≠ 0 := by rintro rfl; simp at hx; exact WithZero.exp_ne_zero hx.symm
  exact ⟨Units.mk0 x h, by simp [v, hx]⟩

@[fun_prop]
theorem continuous_v : Continuous F.v := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, nhds_discrete ℤ]
  rw [Filter.tendsto_pure]
  have hop := IsUltrametricDist.isOpen_sphere (0 : F)
    (norm_ne_zero_iff.mpr x.ne_zero)
  simpa [Filter.Eventually, preimage, v_eq_v] using
    (hop.preimage Units.continuous_val).mem_nhds (x := x) (by simp)

/-- Bundled valuation on nonzero elements. -/
def vHom : Fˣ →ₜ* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (F.v x)
  map_one' := by simp
  map_mul' := by simp
  continuous_toFun := F.continuous_v

@[simp] theorem vHom_apply (x) : F.vHom x = Multiplicative.ofAdd (F.v x) := rfl

@[simp] theorem v_inv (x) : F.v x⁻¹ = -F.v x := map_inv F.vHom x
@[simp] theorem v_div (x y) : F.v (x / y) = F.v x - F.v y := map_div F.vHom x y

@[simp] theorem v_zpow (x) (n : ℤ) : F.v (x ^ n) = n * F.v x := map_zpow F.vHom x n
@[simp] theorem v_pow (x) (n : ℕ) : F.v (x ^ n) = n * F.v x := map_pow F.vHom x n

/-- A chosen uniformizer. -/
def pi : Fˣ := (F.v_surjective 1).choose

@[simp] theorem v_pi : F.v F.pi = 1 := (F.v_surjective 1).choose_spec

theorem v_lt_v {x y : Fˣ} : F.v x < F.v y ↔ ‖(y : F)‖ < ‖(x : F)‖ := by
  rw [← not_le, ← not_le, F.v_le_v]

theorem norm_pi_lt_one : ‖(F.pi : F)‖ < 1 := by
  simpa using (F.v_lt_v (x := 1) (y := F.pi)).mp (by simp)

theorem norm_pi_pos : 0 < ‖(F.pi : F)‖ := norm_pos_iff.mpr F.pi.ne_zero

theorem norm_units (x : Fˣ) : ‖(x : F)‖ = ‖(F.pi : F)‖ ^ F.v x := by
  rw [← norm_zpow, ← Units.val_zpow_eq_zpow_val, ← v_eq_v]
  simp

theorem units_mem_O (x : Fˣ) : (x : F) ∈ F.O ↔ 0 ≤ F.v x := by
  rw [mem_O, ← F.v_one, F.v_le_v]; simp

/-- Additive ball of depth n. -/
def ball (n : ℤ) : Submodule F.O F where
  carrier := {x | ‖x‖ ≤ ‖(F.pi : F)‖ ^ n}
  zero_mem' := by simp; positivity
  add_mem' h h' := (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')
  smul_mem' x y h := by
    change ‖(x : F) * y‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F.mem_O.mp x.2)).trans h

theorem mem_ball {n : ℤ} {x : F} : x ∈ F.ball n ↔ ‖x‖ ≤ ‖(F.pi : F)‖ ^ n := Iff.rfl

theorem units_mem_ball {n : ℤ} {x : Fˣ} : (x : F) ∈ F.ball n ↔ n ≤ F.v x := by
  rw [mem_ball, ← norm_zpow, ← Units.val_zpow_eq_zpow_val, ← v_le_v]
  simp

@[simp] theorem mem_ball_zero {x : F} : x ∈ F.ball 0 ↔ x ∈ F.O := by simp [mem_ball, mem_O]

theorem ball_eq_closedBall (n : ℤ) :
    (F.ball n : Set F) = Metric.closedBall 0 (‖(F.pi : F)‖ ^ n) := by
  ext; simp [mem_ball]

theorem isOpen_ball (n : ℤ) : IsOpen (F.ball n : Set F) := by
  rw [ball_eq_closedBall]; apply IsUltrametricDist.isOpen_closedBall
  exact (zpow_pos F.norm_pi_pos n).ne'

theorem isCompact_ball (n : ℤ) : IsCompact (F.ball n : Set F) := by
  rw [ball_eq_closedBall]; exact isCompact_closedBall ..

instance (n : ℤ) : CompactSpace (F.ball n) := isCompact_iff_compactSpace.mp (F.isCompact_ball _)

theorem isOpen_O : IsOpen (F.O : Set F) := by
  rw [← show (F.ball 0 : Set F) = F.O by ext; simp]
  exact F.isOpen_ball _

theorem ball_anti : Antitone F.ball := fun _ _ h _ hx =>
  F.mem_ball.mpr ((F.mem_ball.mp hx).trans
    (zpow_le_zpow_right_of_le_one₀ F.norm_pi_pos F.norm_pi_lt_one.le h))

theorem mul_mem_ball {x y : F} {m n : ℤ} (hx : x ∈ F.ball m) (hy : y ∈ F.ball n) :
    x * y ∈ F.ball (m + n) := by
  rw [mem_ball, norm_mul, zpow_add₀ F.norm_pi_pos.ne']
  exact mul_le_mul (F.mem_ball.mp hx) (F.mem_ball.mp hy) (norm_nonneg _) (by positivity)


theorem ball_nhds : (𝓝 (0 : F)).HasBasis (fun _ => True) (fun n => (F.ball n : Set F)) := by
  simp_rw [ball_eq_closedBall]
  apply Metric.nhds_basis_closedBall.to_hasBasis
  · intro r hr
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr F.norm_pi_lt_one
    exact ⟨n, trivial, Metric.closedBall_subset_closedBall (by simpa using hn.le)⟩
  · exact fun n _ => ⟨_, zpow_pos F.norm_pi_pos n, Subset.rfl⟩

theorem exists_ball_mem (x : F) : ∃ n, x ∈ F.ball n := by
  by_cases h : x = 0
  · exact ⟨0,h.symm ▸ (F.ball _).zero_mem⟩
  · exact ⟨_, (F.units_mem_ball (x := Units.mk0 x h)).mpr le_rfl⟩

theorem mul_mem_ball_iff (x : Fˣ) (y : F) (n : ℤ) :
    (x : F) * y ∈ F.ball n ↔ y ∈ F.ball (n - F.v x) := by
  rw [mem_ball, mem_ball, norm_mul, norm_units, zpow_sub₀ F.norm_pi_pos.ne',
    le_div_iff₀ (zpow_pos F.norm_pi_pos _), mul_comm]

theorem v_eq_zero (x : Fˣ) : F.v x = 0 ↔ ‖(x : F)‖ = 1 := by
  rw [← F.v_one, F.v_eq_v]; simp


/-- Unit subgroup of depth n. Depth zero gives all integer units. -/
def U (n : ℕ) : Subgroup Fˣ where
  carrier := {x | F.v x = 0 ∧ (x : F) - 1 ∈ F.ball n}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    rw [Units.val_mul, show (x : F) * y - 1 = x * ((y : F) - 1) + (x - 1) by ring]
    exact (F.ball _).add_mem (by simpa [mul_mem_ball_iff, hx.1] using hy.2) hx.2
  inv_mem' {x} hx := by
    refine ⟨by simp [hx.1], ?_⟩
    rw [show (x⁻¹ : Fˣ).val - 1 = -((x⁻¹ : Fˣ).val * ((x : F) - 1)) by simp [mul_sub]]
    rw [neg_mem_iff, mul_mem_ball_iff, v_inv, hx.1, neg_zero, sub_zero]
    exact hx.2

theorem mem_U {x : Fˣ} {n : ℕ} :
    x ∈ F.U n ↔ F.v x = 0 ∧ (x : F) - 1 ∈ F.ball n := Iff.rfl

@[simp] theorem mem_U_zero {x : Fˣ} : x ∈ F.U 0 ↔ F.v x = 0 := by
  rw [mem_U, Nat.cast_zero, mem_ball_zero, and_iff_left_iff_imp]
  exact fun h => F.O.sub_mem ((F.units_mem_O x).mpr h.ge) F.O.one_mem

theorem U_anti : Antitone F.U := fun _ _ h _ hx =>
  ⟨hx.1, F.ball_anti (Int.ofNat_le.mpr h) hx.2⟩


theorem norm_eq_of_sub_lt {x y : F} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [le_antisymm_iff, ← F.valuation_le_iff, ← F.valuation_le_iff, ← le_antisymm_iff]
  apply Valuation.map_eq_of_sub_lt
  rwa [← not_le, valuation_le_iff, not_le]

theorem norm_lt_one_of_mem_ball {x : F} {n : ℤ} (hn : 0 < n) (h : x ∈ F.ball n) :
    ‖x‖ < 1 :=
  (F.mem_ball.mp h).trans_lt (zpow_lt_one₀ F.norm_pi_pos F.norm_pi_lt_one hn)

theorem mem_U_pos {n : ℕ} (hn : 0 < n) {x : Fˣ} :
    x ∈ F.U n ↔ (x : F) - 1 ∈ F.ball n := by
  refine ⟨fun h => h.2, fun h => ⟨(F.v_eq_zero _).mpr ?_, h⟩⟩
  rw [← norm_one (α := F)]
  exact F.norm_eq_of_sub_lt (by
    rw [norm_one]; exact F.norm_lt_one_of_mem_ball (by omega) h)

theorem isOpen_U (n : ℕ) : IsOpen (F.U n : Set Fˣ) :=
  show IsOpen (F.v ⁻¹' {0} ∩ ((· - 1) ∘ Units.val) ⁻¹' F.ball n) from
  ((isOpen_discrete _).preimage F.continuous_v).inter
    ((F.isOpen_ball _).preimage (by fun_prop))


theorem isCompact_U (n : ℕ) : IsCompact (F.U n : Set Fˣ) := by
  have h : Units.val '' (F.U 0 : Set Fˣ) = Metric.sphere 0 1 := by
    ext x
    simp only [mem_image, SetLike.mem_coe, mem_U_zero, v_eq_zero,
      Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · exact fun hx => ⟨Units.mk0 x (norm_ne_zero_iff.mp (by rw [hx]; simp)), hx, rfl⟩
  have hc : IsCompact (F.U 0 : Set Fˣ) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff, h]
    exact isCompact_sphere ..
  exact hc.of_isClosed_subset ((F.U _).isClosed_of_isOpen (F.isOpen_U n))
    (F.U_anti (Nat.zero_le n))

instance (n : ℕ) : CompactSpace (F.U n) := isCompact_iff_compactSpace.mp (F.isCompact_U _)

theorem U_nhds : (𝓝 (1 : Fˣ)).HasBasis (fun _ => True) (fun n => (F.U n : Set Fˣ)) := by
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
  · rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap,
      ← nhds_translation_add_neg, Filter.comap_comap] at ht
    obtain ⟨n, _, h⟩ := (F.ball_nhds.comap _).mem_iff.mp ht
    refine ⟨n.toNat, trivial, fun x hx => h ?_⟩
    simp only [mem_preimage, comp_apply, Units.val_one, ← sub_eq_add_neg]
    exact F.ball_anti (Int.self_le_toNat n) hx.2
  · rintro ⟨n, -, hs⟩
    exact Filter.mem_of_superset ((F.isOpen_U n).mem_nhds (F.U _).one_mem) hs


end OAI.NumberTheory.StrongArtin.Local
