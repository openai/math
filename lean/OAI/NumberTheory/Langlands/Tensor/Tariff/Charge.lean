module

public import OAI.NumberTheory.Langlands.Tensor.Tariff
public import OAI.NumberTheory.Langlands.Tensor.SoftBasic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! # Scalar charges -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Tariff

variable {K : Type} [Field K] (τ : Tariff K)

theorem scale_pos : 0 < τ.scale := by cases τ <;> assumption
theorem scale_ne : τ.scale ≠ 0 := τ.scale_pos.ne'

theorem side_nonneg : 0 ≤ τ.side := by
  cases τ
  · exact le_rfl
  · exact (half_pos ‹_›).le

/-- The underlying absolute value. -/
def abv : AbsoluteValue K ℝ := match τ with
  | .finite v _ _ _ => v
  | .infinite σ _ _ => (NormedField.toAbsoluteValue ℂ).comp σ.injective

theorem abs_eq_abv (x) : τ.abs x = τ.abv x := by cases τ <;> rfl

theorem abs_nonneg (x) : 0 ≤ τ.abs x := by rw [abs_eq_abv]; exact τ.abv.nonneg x

theorem isNonarchimedean (h : τ.side = 0) : IsNonarchimedean τ.abs := by
  cases τ
  · exact ‹IsNonarchimedean _›
  · exact False.elim ((half_pos ‹_›).ne' h)

/-- Express a charge in raw size. -/
def size (a : WithBot ℝ) : ℝ :=
  mass τ.scale a

theorem strictMono_size : StrictMono τ.size := strictMono_mass τ.scale_pos

@[simp] theorem size_nonneg (a) : 0 ≤ τ.size a := mass_nonneg ..
@[simp] theorem size_bot : τ.size ⊥ = 0 := mass_bot τ.scale_ne
@[simp] theorem size_zero : τ.size 0 = 1 := mass_zero _
theorem size_add (a b) : τ.size (a+b) = τ.size a * τ.size b := mass_add ..

@[simp] theorem size_charge (x) : τ.size (τ.charge x) = τ.abs x :=
  mass_credit τ.scale_ne (τ.abs_nonneg _)

theorem charge_le_iff {x a} : τ.charge x ≤ a ↔ τ.abs x ≤ τ.size a := by
  rw [← τ.strictMono_size.le_iff_le, size_charge]

@[simp] theorem charge_eq_bot {x} : τ.charge x = ⊥ ↔ x = 0 := by
  rw [← τ.strictMono_size.injective.eq_iff, size_charge, size_bot, abs_eq_abv]
  exact τ.abv.eq_zero

@[simp] theorem charge_zero : τ.charge 0 = ⊥ := τ.charge_eq_bot.mpr rfl

@[simp] theorem charge_one : τ.charge 1 = 0 :=
  τ.strictMono_size.injective (by simp [abs_eq_abv])

@[simp] theorem charge_neg (x) : τ.charge (-x) = τ.charge x :=
  τ.strictMono_size.injective (by simp [abs_eq_abv])

theorem charge_mul (x y) : τ.charge (x*y) = τ.charge x + τ.charge y :=
  τ.strictMono_size.injective (by simp [size_add, abs_eq_abv])

variable {ι : Type*}

theorem charge_prod (s : Finset ι) (f : ι → K) :
    τ.charge (∏ i ∈ s, f i) = ∑ i ∈ s, τ.charge (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.prod_insert h, Finset.sum_insert h, charge_mul, ih]

theorem charge_add_nonarch (h : τ.side = 0) (x y) :
    τ.charge (x+y) ≤ max (τ.charge x) (τ.charge y) := by
  rw [charge_le_iff, τ.strictMono_size.monotone.map_max, size_charge, size_charge]
  exact τ.isNonarchimedean h ..

theorem charge_sum_nonarch (h : τ.side = 0) {a} {s : Finset ι} {f : ι → K}
    (hf : ∀ i ∈ s, τ.charge (f i) ≤ a) :
    τ.charge (∑ i ∈ s, f i) ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (τ.charge_add_nonarch h _ _).trans (max_le (hf _ (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj)))

theorem charge_sum [Fintype ι] (f : ι → K) :
    τ.charge (∑ i, f i) ≤ soft (τ.side + τ.side) (fun i => τ.charge (f i)) := by
  by_cases h : τ.side = 0
  · exact τ.charge_sum_nonarch h (fun i _ => le_soft _ (fun i => τ.charge (f i)) i)
  have hs : τ.side + τ.side = τ.scale := by
    cases τ
    · exact (h rfl).elim
    · exact add_halves _
  rw [hs, charge_le_iff, size, mass_soft τ.scale_pos]
  change _ ≤ ∑ᶠ i, τ.size (τ.charge (f i))
  simp only [finsum_eq_sum_of_fintype, size_charge, abs_eq_abv]
  exact τ.abv.sum_le ..

@[simp] theorem side_trivial : (trivial : Tariff K).side = 0 := rfl

open Classical in
theorem charge_trivial {x : K} (h : x ≠ 0) : trivial.charge x = 0 :=
  trivial.strictMono_size.injective (by rw [size_charge, size_zero]; exact AbsoluteValue.trivial_apply h)

end OAI.NumberTheory.Langlands.Tensor.Tariff
