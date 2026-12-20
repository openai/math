module

public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeHat
public import OAI.NumberTheory.RankCircuits.XL.Auto.StrongRes
public import OAI.NumberTheory.RankCircuits.XL.Auto.UpLevel

/-!
# Rational matrices in a Hecke step
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

/-- [[q,n],[0,1]]. -/
def stepA (q : Primes) (n : ℕ) : QG :=
  QG.upper n * QG.primeA q

/-- Remove q entry of a profinite integer n. -/
def offQ (q : Primes) (n : ℕ) : ZHat :=
  fun l => if l = q then 0 else n

/-- Companion with q-entry 1. -/
def stepAK (q : Primes) (n : ℕ) : KA :=
  KA.upper (offQ q n) * KA.diagA (primeHat q)

variable (q : Primes) (n : ℕ)

lemma qrat_stepA :
    qrat q (stepA q n) = GL2.upper (n : ℚ_[q]) * A q := by
  simp [stepA,qrat_primeA,A]

@[simp] lemma stepAK_self : stepAK q n q = 1 := by simp [stepAK,offQ]

lemma kin_stepAK {l : Primes} (h : l ≠ q) :
    kin l (stepAK q n l) = qrat l (stepA q n) := by
  simp [stepAK,stepA,offQ,h,qrat_primeA,kinUnit_primeHat h]

lemma stepAK_mem (N : ℕ) : stepAK q n ∈ (Level.gamma1 N).ka :=
  (Level.mem_ka ..).mpr fun _ =>
    (flagOne _ _).mul_mem (upper_mem_flagOne ..) (diagA_mem_flagOne ..)

/-- Rational representatives [[q,i*N],[0,1]], [[1,0],[0,q]]. -/
def step (N : ℕ) : Option (Fin q.val) → QG
  | some i => stepA q (i.val * N)
  | none => QG.primeD q

def stepK (N : ℕ) : Option (Fin q.val) → KA
  | some i => stepAK q (i.val * N)
  | none => KA.diagD (primeHat q)

variable (N : ℕ) (i : Option (Fin q.val))

@[simp] lemma det_step : (step q N i).m.det = primeRat q := by
  cases i <;> simp [step,stepA]

@[simp] lemma step_c : (step q N i).m.c = 0 := by
  cases i <;> simp [step,stepA]

@[simp] lemma stepK_self : stepK q N i q = 1 := by
  cases i <;> simp [stepK]

lemma kin_stepK {l : Primes} (h : l ≠ q) :
    kin l (stepK q N i l) = qrat l (step q N i) := by
  cases i
  · simp [stepK,step,qrat_primeD,kinUnit_primeHat h]
  · exact kin_stepAK _ _ h

lemma hereG_step :
    hereG q (qrat q (step q N i)) =
      irat (step q N i) * ig ((stepK q N i)⁻¹) := by
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|h
  · simp
  · simp [h,kin_stepK _ _ _ h]

lemma qrat_step_none :
    qrat q (step q N none) = beta q := by simp [step,qrat_primeD,beta]

lemma qrat_step_one :
    qrat q (step q 1 i) = transfer q i := by
  cases i
  · exact qrat_step_none ..
  · simp [step,qrat_stepA,A,transfer,alpha]

lemma hereG_alpha (i : Fin q.val) :
    hereG q (alpha q i) = irat (stepA q i.val) * ig ((stepAK q i.val)⁻¹) := by
  rw [show alpha q i = transfer q (some i) from rfl,← qrat_step_one,hereG_step]
  simp only [step,stepK,mul_one]

variable {q N}

lemma not_dvd (e : q.val ≡ 1 [MOD N]) : ¬ q.val ∣ N := by
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one] at e
  rw [← q.property.coprime_iff_not_dvd,← ZMod.isUnit_iff_coprime,e]
  exact isUnit_one

lemma stepK_res [NeZero N] (e : q.val ≡ 1 [MOD N]) :
    KA.res N (stepK q N i) = 1 := by
  have p : UnitHat.res N (primeHat q) = 1 := Units.ext (by
    rw [primeHat_res (not_dvd e),Units.val_one,← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff]
    exact e)
  cases i with
  | none => simp [stepK,p]
  | some i =>
    have h : offQ q (i.val*N) = offQ q i.val * (N : ZHat) := by
      funext l
      by_cases h : l = q <;> simp [offQ,h]
    simp [stepK,stepAK,h,p]

lemma Hec_step {X : Type*} [AddCommGroup X] [DistribMulAction GA X] {x : X}
    (h : Sph q x) (n : ¬ q.val ∣ N) :
    Hec q x = ∑ i, hereG q (qrat q (step q N i)) • x := by
  rw [Hec_eq,Fintype.sum_option,qrat_step_none,add_comm]
  rw [Up_lifts ((lifts_fin q).mul_unit ((padic_isUnit_natCast q N).mpr n))
    (h.stable (flagOne q 1))]
  simp [step,qrat_stepA]

end Hecke

end OAI.NumberTheory.RankCircuits.XL.Auto
