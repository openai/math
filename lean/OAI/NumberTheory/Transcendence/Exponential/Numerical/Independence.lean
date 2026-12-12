module

public import OAI.NumberTheory.Transcendence.Exponential.Headline
public import OAI.NumberTheory.Transcendence.Exponential.Numerical.OverLog
public import OAI.NumberTheory.Transcendence.Shared.PrimeLogs
import OAI.NumberTheory.Transcendence.Shared.TatePi
import OAI.NumberTheory.Transcendence.Fields.Pair

/-! Headline independence from log/exponential independence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex IntermediateField

universe u

theorem LogAI.ai_with_pi (h : LogAI.{u}) {ι : Type u} {ℓ : ι → ℂ}
    (hm : ∀ i, exp (ℓ i) ∈ qbar)
    (hi : LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ)) :
    AlgebraicIndependent qbar (fun i : Option ι => i.elim (Real.pi : ℂ) ℓ) := by
  have ht := h _ _ (by rintro (_ | i); simp; exact hm i) hi
  rw [ai_option_iff, Transcendental, ← mem_acl] at ht ⊢
  rwa [← tatePeriod_mem_iff_pi]

theorem PiAndPrimeLogs.assemblyStep : LogAI.{0} → PiAndPrimeLogs :=
  fun h => h.ai_with_pi (fun p => primeLog_mem_logSpace p)
    linearIndependent_tatePeriod_primeLog

theorem pi_mem_logField : (Real.pi : ℂ) ∈ logField :=
  (tatePeriod_mem_iff_pi _).mp (mem_logField (by simp))

theorem PiAndPrimeLogs.pi (h : PiAndPrimeLogs) : Transcendental qbar (Real.pi : ℂ) :=
  AlgebraicIndependent.transcendental h none


theorem TauAndLogs.assemblyStep : LogAI.{0} → TauAndLogs := by
  intro h
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hpq : p ≠ q := by
    intro he
    have h := congrArg (fun r : Nat.Primes => r.val) he
    change 2 = 3 at h
    omega
  let x : Option Nat.Primes → ℂ := fun i => i.elim tatePeriod primeLog
  have hx := h _ x (by
    rintro (_ | r)
    · simp [x]
    · exact primeLog_mem_logSpace r)
    linearIndependent_tatePeriod_primeLog
  let f : Fin 3 → Option Nat.Primes := ![none, some p, some q]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, hpq, hpq.symm]
  have he : x ∘ f = ![tatePeriod, ↑(Real.log 2), ↑(Real.log 3)] := by
    funext i
    fin_cases i <;> simp [x, f, primeLog, p, q, Option.elim]
  have := hx.comp f hf
  rw [he] at this
  exact this

theorem TauAndLogs.log_two (h : TauAndLogs) : Transcendental qbar (Real.log 2 : ℂ) :=
  AlgebraicIndependent.transcendental h 1

theorem ExpLogAI.assemblyStep : LogAI.{u} → ExpOverLog → ExpLogAI.{u} := by
  intro h h' ι ℓ hm hi β hβ hβ0
  rw [ai_option_iff]
  refine ⟨h ι ℓ hm hi, fun halg => ?_⟩
  exact h' ⟨β, hβ⟩ (Subtype.coe_ne_coe.mp hβ0) (halg.mono_base
    (adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun i => mem_logField (hm i))))


theorem ExpAndPi.assemblyStep : PiAndPrimeLogs → ExpOverLog → ExpAndPi := by
  intro h h' β hβ hβ0
  rw [ai_pair_iff]
  exact ⟨h.pi, fun halg => h' ⟨β, hβ⟩ (Subtype.coe_ne_coe.mp hβ0)
    (halg.mono_base (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr pi_mem_logField)))⟩

theorem EAndPi.assemblyStep : ExpAndPi → EAndPi := by
  intro h
  rw [EAndPi, ofReal_exp, ofReal_one]
  exact h 1 qbar.one_mem one_ne_zero

theorem SumAndProduct.assemblyStep : EAndPi → SumAndProduct := by
  intro h
  rw [SumAndProduct, ofReal_add, ofReal_mul]
  exact AlgebraicIndependent.pair_add_mul h

end OAI.NumberTheory.Transcendence.Exponential
