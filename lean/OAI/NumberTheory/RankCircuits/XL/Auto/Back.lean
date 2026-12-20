module

public import OAI.NumberTheory.RankCircuits.XL.Auto.SectHecke
public import OAI.NumberTheory.RankCircuits.XL.Auto.Central

/-!
# Symbol evaluation under Hecke
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Hecke

variable (q : Primes)

/-- Positive adjugate companion of step. -/
def back (i : Option (Fin q.val)) : QG :=
  QG.scalar (primeRat q) * (step q 1 i)⁻¹

def backK (i : Option (Fin q.val)) : KA :=
  KA.scalar (primeHat q) * (stepK q 1 i)⁻¹

@[simp] lemma back_none : back q none = QG.primeA q := by
  rw [back,step,mul_inv_eq_iff_eq_mul]
  exact QG.ext (GL2.diagA_mul_diagD _).symm

@[simp] lemma back_some (i : Fin q.val) :
    back q (some i) = QG.primeD q * QG.upper (-(i.val : ℚ)) := by
  rw [back,step,mul_one,stepA,mul_inv_eq_iff_eq_mul]
  apply QG.ext
  ext <;> simp

variable (i : Option (Fin q.val))

@[simp] lemma det_back : (back q i).m.det = primeRat q := by
  cases i <;> simp

@[simp] lemma backK_self : backK q i q = 1 := by simp [backK]

lemma kin_backK {l : Primes} (h : l ≠ q) :
    kin l (backK q i l) = qrat l (back q i) := by
  rw [back,backK,map_mul,qrat_primeScalar]
  simp [kinUnit_primeHat h,kin_stepK _ _ _ h]

end Hecke

lemma Centered.sect {X : Type*} [MulAction QG X] {s : Sect X} (c : Centered s)
    (g : GA) {z : GA} (m : z ∈ Subgroup.center GA) :
    s (z * g) = s g := by
  rw [← Subgroup.mem_center_iff.mp m g,← Sect.shift_apply,c _ m]

open Hecke

lemma Symb.Hec_back {W : Type*} [AddCommGroup W]
    {s : Symb W} {q : Primes} (c : Centered s) (h : Sph q s) (k : KA) (x y : P) :
    Hec q s (ig k) x y =
      ∑ i, s (ig (backK q i * k)) (back q i • x) (back q i • y) := by
  rw [Sect.Hec_ig_one h,Paths.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have m : ig (KA.scalar (primeHat q)) ∈ Subgroup.center GA :=
    (ig_mem_center _).mpr ((KA.mem_center_iff _).mpr ⟨_,rfl⟩)
  rw [Paths.shift_apply,backK,mul_assoc,map_mul ig (KA.scalar _),c.sect _ m,back]
  simp [mul_smul]

end OAI.NumberTheory.RankCircuits.XL.Auto
