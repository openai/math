module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Height
import OAI.NumberTheory.Langlands.PlaceAbsoluteValues

/-!
# Height budget

Each product consumes at most four chunks. The base denominator at scale `M` absorbs
any fixed denominator prime to ℓ to powers O(M^79), and the archimedean budget absorbs
any exp(O(M^79)).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate
open Real

def bits (ℓ M : ℕ) := (Finset.Icc 1 M).filter fun d ↦ 8 * d ≤ M ∧ ℓ.Coprime d

def pool (ℓ M : ℕ) := (∏ i ∈ bits ℓ M, i) ^ (M ^ 80)

def budget (M : ℕ) := exp ((M : ℝ) ^ 80)

lemma one_budget (M) : 1 ≤ budget M := one_le_exp_iff.mpr (by positivity)

lemma pool_pos (ℓ M) : 0 < pool ℓ M := by
  refine pow_pos (Finset.prod_pos ?_) _
  simp only [bits, Finset.mem_filter, Finset.mem_Icc]
  omega

lemma pool_coprime (ℓ M : ℕ) : ℓ.Coprime (pool ℓ M) := by
  refine Nat.Coprime.pow_right _ (Nat.Coprime.prod_right ?_)
  exact fun i hi ↦ (Finset.mem_filter.mp hi).2.2

lemma pool_cap (ℓ M) : (pool ℓ M : ℝ) ^ 4 ≤ Packet.cap M := by
  have card : ((bits ℓ M).card : ℝ) ≤ M := by
    exact_mod_cast show (bits ℓ M).card ≤ M from
      (Finset.card_filter_le ..).trans (by simp)
  have base : ∏ i ∈ bits ℓ M, (i : ℝ) ≤ exp ((M : ℝ) ^ 2 / 4) := calc
    _ ≤ ∏ _i ∈ bits ℓ M, exp ((M : ℝ) / 8) := by
      refine Finset.prod_le_prod₀ (by intros; positivity) fun i hi ↦ ?_
      have : 8 * (i : ℝ) ≤ M := by exact_mod_cast (Finset.mem_filter.mp hi).2.1
      linarith [add_one_le_exp ((M : ℝ) / 8)]
    _ ≤ _ := by
      rw [Finset.prod_const, ← exp_nat_mul, exp_le_exp]
      nlinarith
  rw [pool, Nat.cast_pow, Nat.cast_prod]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) base _) _) ?_
  rw [← exp_nat_mul, ← exp_nat_mul, Packet.cap, exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

lemma budget_cap : ∀ᶠ M : ℕ in atTop, budget M ^ 4 ≤ Packet.cap M := by
  filter_upwards [eventually_ge_atTop 2] with M hM
  rw [budget, ← exp_nat_mul, Packet.cap, exp_le_exp,
    show 82 = 2 + 80 from rfl, pow_add]
  have : 2 ≤ (M : ℝ) := by exact_mod_cast hM
  exact mul_le_mul_of_nonneg_right (by push_cast; nlinarith) (by positivity)

lemma budget_absorb (C : ℝ) : ∀ᶠ M : ℕ in atTop, exp (C * (M : ℝ) ^ 79) ≤ budget M := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)]
    with M hM
  rw [budget, exp_le_exp, pow_succ' _ 79]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

lemma budget_large (C : ℝ) : ∀ᶠ M : ℕ in atTop, C ≤ budget M := by
  exact ((tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 80 ≠ 0)).comp
    tendsto_natCast_atTop_atTop))).eventually (eventually_ge_atTop C)

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma pool_absorb (d : ℕ) (hd : ℓ.Coprime d) (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ j : ℕ, (j : ℝ) ≤ C * (M : ℝ) ^ 79 → d ^ j ∣ pool ℓ M := by
  have pos : 1 ≤ d := Nat.pos_of_ne_zero (by
    rintro rfl
    simp [(Fact.out : ℓ.Prime).ne_one] at hd)
  filter_upwards [eventually_ge_atTop (8 * d), budget_absorb C] with M large hM j hj
  have i : d ∈ bits ℓ M := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨pos, by omega⟩, large, hd⟩
  have le : j ≤ M ^ 80 := by exact_mod_cast hj.trans (exp_le_exp.mp hM)
  exact (pow_dvd_pow _ le).trans (pow_dvd_pow_of_dvd
    (Finset.dvd_prod_of_mem (fun i ↦ i) i) _)

namespace Model

variable (m : Model ℓ)

/-- Extra denominator `d` and cost in chunks `k`. -/
structure Stamp (M k d : ℕ) (x : m.E) : Prop where
  coprime : ℓ.Coprime d
  small : Small (pool ℓ M ^ k * d) (budget M ^ k) x

variable {m} {M k k' d e : ℕ} {x y : m.E}

namespace Stamp

lemma mono (s : m.Stamp M k d x) (hk : k ≤ k') (hd : d ∣ e) (he : ℓ.Coprime e) :
    m.Stamp M k' e x :=
  ⟨he, s.small.mono (mul_dvd_mul (pow_dvd_pow _ hk) hd)
    (pow_le_pow_right₀ (one_budget _) hk)⟩

lemma cost (s : m.Stamp M k d x) (hk : k ≤ k') : m.Stamp M k' d x :=
  s.mono hk dvd_rfl s.coprime

lemma mul (s : m.Stamp M k d x) (t : m.Stamp M k' e y) :
    m.Stamp M (k + k') (d * e) (x * y) :=
  ⟨s.coprime.mul_right t.coprime, by
    rw [pow_add, pow_add, mul_mul_mul_comm]
    exact s.small.mul t.small⟩

lemma times (s : m.Stamp M k 1 x) (t : m.Stamp M k' e y) :
    m.Stamp M (k + k') e (x * y) := by
  simpa only [one_mul] using s.mul t

lemma local_int (s : m.Stamp M k d x) : ‖m.φ x‖ ≤ 1 := by
  let D := pool ℓ M ^ k * d
  have unit : ‖(D : m.K)‖ = 1 := by
    rw [← m.τ.2.norm_map_of_map_zero (map_zero m.τ.val), map_natCast,
        ← map_natCast (algebraMap ℚ_[ℓ] (QpBar ℓ)), norm_algebraMap'']
    exact Padic.norm_natCast_eq_one_iff.mpr
      (((pool_coprime _ _).pow_right k).mul_right s.coprime)
  have le : ‖m.φ (D * x)‖ ≤ 1 := by
    rw [Model.φ, Place.norm_algebraMap]
    exact m.v.abv_int_le_one ⟨D * x, s.small.integral⟩
  rwa [map_mul, map_natCast, norm_mul, unit, one_mul] at le

end Stamp

lemma stamp_of (h : Small (pool ℓ M) (budget M) x) : m.Stamp M 1 1 x :=
  ⟨by simp, by simpa⟩

variable {F : Type} [Field F]

lemma absorb_pow (d : ℕ) (hd : ℓ.Coprime d) (C H : ℝ) (hh : 0 ≤ H) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℕ, (k : ℝ) ≤ C * (M : ℝ) ^ 79 →
      ∀ x : F, Small (d ^ k) (H ^ k) x → Small (pool ℓ M) (budget M) x := by
  filter_upwards [pool_absorb d hd C, budget_absorb (H * C)] with M pool bd k hk x s
  refine s.mono (pool k hk) ?_
  calc
    _ ≤ (exp H) ^ k := by gcongr; linarith [add_one_le_exp H]
    _ ≤ _ := le_trans (by
      rw [← exp_nat_mul, exp_le_exp, mul_comm, mul_assoc]
      gcongr) bd

lemma absorb_signed (x : F) (d : ℕ) (hd : ℓ.Coprime d) (C H : ℝ) (hh : 0 ≤ H)
    (h : Small d H x) (g : Small d H x⁻¹) :
    ∀ᶠ M : ℕ in atTop, ∀ k : ℤ, |(k : ℝ)| ≤ C * (M : ℝ) ^ 79 →
      Small (pool ℓ M) (budget M) (x ^ k) := by
  filter_upwards [absorb_pow (F := F) d hd C H hh] with M t k hk
  apply t k.natAbs (by simpa)
  cases k with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact g.pow (n + 1)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
