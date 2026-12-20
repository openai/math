module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Components
public import OAI.NumberTheory.RankCircuits.XL.Auto.Step

/-!
# Hecke evaluation on components
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open Hecke

namespace Sect

variable {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
    {s : Sect X} {N : ℕ}

section

variable (q : Primes)

lemma Up_one (h : Fixed (Level.gamma1 N) s) :
    (Up q s) 1 = ∑ i : Fin q.val, stepA q i.val • s 1 := by
  rw [Up_eq,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hereG_alpha,mul_smul,h.eq_ig ((Level.gamma1 N).ka.inv_mem (stepAK_mem q _ _)),
    shift_apply,one_mul]
  simpa using s.equiv (stepA q i.val) 1

lemma beta_split :
    hereG q (beta q) =
      (irat (QG.primeA q))⁻¹ * Zq q * ig (KA.diagA (primeHat q)) := by
  rw [irat_primeA]
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|ne
  · simp [beta,Zq, ← GL2.diagA_mul_diagD]
  · simp [ne,Zq]

lemma Hec_one (h : Fixed (Level.gamma1 N) s) :
    (Hec q s) 1 = (Up q s) 1 + (QG.primeA q)⁻¹ • (Zq q • s) 1 := by
  rw [Hec_eq,add_apply,beta_split,mul_smul,h.eq_ig (Level.diagA_mem_gamma1 _ _),
    mul_smul,← map_inv,← (Zq q • s).equiv,shift_apply,one_mul,mul_one]

end

variable {q : Primes}

lemma Hec_ig (h : Sph q s) (n : ¬ q.val ∣ N) (k : KA) :
    Hec q s (ig k) = ∑ i, step q N i • s (ig ((stepK q N i)⁻¹ * k)) := by
  have z : evG q (ig k) ∈ integral q := ⟨_,rfl⟩
  rw [← one_mul (ig k), ← shift_apply,h.shift_hec _ z,Hec_step (h.shift _ z) n,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [shift_apply,shift_apply,one_mul,hereG_step,mul_assoc,equiv,map_mul ig]

lemma Hec_congr (h : Fixed (Level.full N) s)
    (e : q.val ≡ 1 [MOD N]) (k : KA) :
    Hec q s (ig k) = ∑ i, step q N i • s (ig k) := by
  have n := not_dvd e
  have : NeZero N := ⟨fun z => n (by rw [z]; simp)⟩
  rw [Hec_ig (h.sph (Level.full_of_not_dvd n)) n]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (step q N i • ·) (h.of_res (by rw [map_mul,map_inv,stepK_res _ e,inv_one,one_mul]))

lemma Hec_ig_one (h : Sph q s) (k : KA) :
    Hec q s (ig k) = ∑ i, step q 1 i • s (ig ((stepK q 1 i)⁻¹ * k)) :=
  Hec_ig h q.property.not_dvd_one k

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
