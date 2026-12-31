module

public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.Place.Period

/-!
# Rational places and periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Place

open _root_.NumberField Set

def ratEquiv : Place ℚ ≃ Option Nat.Primes where
  toFun
    | finite v => some v.p
    | infinite _ => none
  invFun
    | some p => finite (FinPlace.ratEquiv.symm p)
    | none => infinite default
  left_inv
    | finite v => congrArg finite (FinPlace.ratEquiv.symm_apply_apply v)
    | infinite _ => congrArg infinite (Subsingleton.elim ..)
  right_inv
    | some p => congrArg some (FinPlace.ratEquiv.apply_symm_apply p)
    | none => rfl

@[simp] theorem ratEquiv_finite (v : FinPlace ℚ) : ratEquiv (.finite v) = some v.p := rfl

@[simp] theorem ratEquiv_infinite (v : InfinitePlace ℚ) :
    ratEquiv (.infinite v) = none := rfl

@[simp] theorem ratEquiv_symm_some (p : Nat.Primes) :
    ratEquiv.symm (some p) = finite (FinPlace.ratEquiv.symm p) := rfl

@[simp] theorem ratEquiv_symm_none :
    ratEquiv.symm none = infinite default := rfl

theorem isGLB_period {F : Type} [Field F] [NumberField F] (v : Place F) :
    IsGLB {t | t ∈ v.times ∧ 0 < t} v.period := by
  cases v with
  | infinite v =>
    have e : {t | t ∈ (infinite v).times ∧ 0 < t} = Ioi 0 := by ext; exact and_iff_right trivial
    rw [e]
    exact isGLB_Ioi
  | finite v =>
    apply IsLeast.isGLB
    refine ⟨⟨(finite v).period_mem_times, finite_period_pos v⟩, ?_⟩
    rintro t ⟨⟨n,rfl⟩,ht⟩
    beta_reduce at ht ⊢
    rw [zsmul_eq_mul] at ht ⊢
    have hn : (0 : ℝ) < n := pos_of_mul_pos_left ht (finite_period_pos v).le
    have hn1 : (1 : ℤ) ≤ n := Int.add_one_le_iff.mpr (by exact_mod_cast hn)
    exact le_mul_of_one_le_left (finite_period_pos v).le (by exact_mod_cast hn1)

theorem period_injective : Function.Injective (period (F := ℚ)) := by
  rintro (v | v) (w | w) h
  · congr
    have he : (v.q : ℝ) = w.q := Real.log_injOn_pos
      (by rw [mem_Ioi]; exact_mod_cast lt_trans zero_lt_one v.one_lt_q)
      (by rw [mem_Ioi]; exact_mod_cast lt_trans zero_lt_one w.one_lt_q) h
    rw [v.q_rat, w.q_rat] at he
    apply FinPlace.p_injective
    apply Subtype.ext
    exact_mod_cast he
  · exact ((finite_period_pos v).ne' h).elim
  · exact ((finite_period_pos w).ne h).elim
  · exact congrArg infinite (Subsingleton.elim ..)

theorem times_injective : Function.Injective (times (F := ℚ)) := by
  intro v w h
  apply period_injective
  exact (isGLB_period v).unique (by rw [h]; exact isGLB_period w)

end OAI.NumberTheory.Langlands.Place
