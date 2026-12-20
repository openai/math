module

public import OAI.NumberTheory.RankCircuits.XL.Auto.SectHecke

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Auto Auto.Hecke

/-- Reading at diag(a,1). -/
def flank (a : UnitHat) : GA := ig (KA.diagA a)

variable {X : Type*} [AddCommGroup X] [DistribMulAction QG X]
  {s : Sect X} {N : ℕ} [NeZero N]

lemma flank_ext {t : Sect X} (hs : Fixed (Level.full N) s)
    (ht : Fixed (Level.full N) t) (h : ∀ a, s (flank a) = t (flank a)) :
    s = t :=
  (cover_comp N).ext hs ht fun _ => h _

lemma flank_res (hs : Fixed (Level.full N) s) {a b : UnitHat}
    (hab : UnitHat.res N a = UnitHat.res N b) :
    s (flank a) = s (flank b) :=
  hs.of_res (by simp [hab])

lemma flank_mul (a b : UnitHat) : flank (a*b) = flank a * flank b := by
  simp [flank]

lemma flank_hec {q : Primes} (hq : ¬ q.val ∣ N) (hs : Fixed (Level.full N) s)
    (c : Centered s) (a : UnitHat) :
    Hec q s (flank a) = step q N none • s (flank (primeHat q * a)) +
      ∑ i : Fin q.val, step q N (some i) • s (flank ((primeHat q)⁻¹ * a)) := by
  rw [flank, Sect.Hec_ig (hs.sph (Level.full_of_not_dvd hq)) hq, Fintype.sum_option]
  congr 1
  · congr 1
    let u := primeHat q
    change s (ig ((KA.diagD u)⁻¹ * KA.diagA a)) = s (ig (KA.diagA (u*a)))
    have z : ig (KA.scalar u) ∈ Subgroup.center GA :=
      (ig_mem_center _).mpr ((KA.mem_center_iff _).mpr ⟨_,rfl⟩)
    conv_lhs => rw [← c _ z]
    rw [Sect.shift_apply, Subgroup.mem_center_iff.mp z _, ← map_mul, ← mul_assoc]
    have sc : KA.diagA u * KA.diagD u = KA.scalar u :=
      funext fun _ => GL2.diagA_mul_diagD _
    rw [← sc, mul_inv_cancel_right, map_mul KA.diagA]
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply hs.of_res
    -- like Hecke.stepK_res
    have h : offQ q (i.val*N) = offQ q i.val * (N : ZHat) := by
      funext l
      by_cases h : l = q <;> simp [offQ,h]
    simp [stepK,stepAK,h]

end OAI.NumberTheory.RankCircuits.XL.GK
