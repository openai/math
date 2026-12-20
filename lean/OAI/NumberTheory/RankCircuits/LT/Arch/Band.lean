module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Prism
public import OAI.NumberTheory.RankCircuits.LT.Amp.Stone

/-!
# Trace recurrence and moment determination
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

def color : ℕ → ℂ → ℂ → ℂ
| 0, _, _ => 1
| 1, t, _ => t
| n+2, t, d => t * color (n+1) t d - d * color n t d

@[fun_prop] lemma color_cont {T : Type*} [TopologicalSpace T] (n)
    {t d : T → ℂ} (ht : Continuous t) (hd : Continuous d) :
    Continuous (fun x => color n (t x) (d x)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [color]; exact continuous_const
  | one => simpa only [color]
  | more n h₀ h₁ => simp only [color]; exact (ht.mul h₁).sub (hd.mul h₀)

open Polynomial in
private lemma recurrence (a b c d : ℂ) (m : ℕ) :
    color m (a+d) (a*d-b*c) =
      ∑ i ∈ Finset.range (m+1), (coeffPoly m i a b c d).coeff i := by
  let P (n i : ℕ) := coeffPoly n i a b c d
  change _ = ∑ i ∈ Finset.range (m+1), (P m i).coeff i
  induction m using Nat.twoStepInduction with
  | zero => simp [color,P,coeffPoly]
  | one => simp [color,P,coeffPoly,Finset.sum_range_succ,add_comm]
  | more n h₀ h₁ =>
    rw [color,h₀,h₁]
    have A (n i) : P (n+1) (i+1) = (C a * X + C c) * P n i := by
      simp only [P,coeffPoly,pow_succ', Nat.succ_sub_succ_eq_sub, mul_assoc]
    have B (n i) (h : i ≤ n) : P (n+1) i = (C b * X + C d) * P n i := by
      simp only [P,coeffPoly,show n+1-i=n-i+1 by omega,pow_succ']
      ring
    have A' i : (P (n+2) (i+1)).coeff (i+1) =
        a * (P (n+1) i).coeff i + c * (P (n+1) i).coeff (i+1) := by
      rw [A,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,coeff_C_mul]
    have D i (hi : i ∈ Finset.range (n+1)) :
        d * (P (n+1) (i+1)).coeff (i+1) - c * (P (n+1) i).coeff (i+1) =
          (a*d-b*c) * (P n i).coeff i := by
      rw [A,B n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      simp only [add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]
      ring
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [A',Finset.sum_add_distrib, ← Finset.mul_sum]
    have H := Finset.sum_congr rfl D
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at H
    have z : (P (n+1) (n+1)).coeff (n+1+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (coeffPoly_degree le_rfl _ _ _ _))
    have b0 : (P (n+2) 0).coeff 0 = d * (P (n+1) 0).coeff 0 := by
      rw [B _ _ (by omega)]
      simp
    rw [← H, Finset.sum_range_succ' (fun i => (P (n+1) i).coeff i),
      Finset.sum_range_succ (fun i => (P (n+1) i).coeff (i+1)) (n+1), z, b0]
    ring

lemma color_trace (g : GL2 ℂ) (n : ℕ) :
    color n (g.a+g.d) (det g) = ∑ i : Index n, cell i i g := by
  rw [val_det, recurrence, ← Fin.sum_univ_eq_sum_range]
  rfl

def stripe (m n : ℕ) (x : ℝ × ℝ) : ℂ :=
  (x.2:ℂ)^m * color n x.1 x.2

@[fun_prop] lemma stripe_cont (m n) : Continuous (stripe m n) := by unfold stripe; fun_prop

lemma stripe_ext {A B : Amp (ℝ × ℝ)} (h : ∀ m n, A (stripe m n) = B (stripe m n)) :
    A = B := by
  let p (r m n : ℕ) (x : ℝ × ℝ) := (x.1:ℂ)^r * stripe m n x
  have c r m n : Continuous (p r m n) := by unfold p; fun_prop
  have all (r m n) : A (p r m n) = B (p r m n) := by
    induction r generalizing m n with
    | zero => simpa only [p,pow_zero,one_mul] using h m n
    | succ r ih =>
      cases n with
      | zero =>
        rw [show p (r+1) m 0 = p r m 1 by funext; simp [p,stripe,color]; ring, ih]
      | succ n =>
        rw [show p (r+1) m (n+1) = (fun x => p r m (n+2) x + p r (m+1) n x) by
            funext x; unfold p stripe; simp only [color]; ring,
          A.eval_add (c ..) (c ..), ih, ih]
        exact (B.eval_add (c ..) (c ..)).symm
  have tests : Amp.Tests (fun g => ∃ r m, g = p r m 0) := by
    constructor
    · rintro _ ⟨r,m,rfl⟩; exact c ..
    · exact ⟨0,0,by funext; simp [p,stripe,color]⟩
    · rintro _ _ ⟨r,m,rfl⟩ ⟨s,n,rfl⟩
      exact ⟨r+s,m+n,by funext; simp [p,stripe,color,pow_add]; ring⟩
    · rintro _ ⟨r,m,rfl⟩
      exact ⟨r,m,by funext; simp [p,stripe,color]⟩
  refine tests.ext_amp (fun x y e => Prod.ext ?_ ?_) ?_
  · simpa [p,stripe,color] using e _ ⟨1,0,rfl⟩
  · simpa [p,stripe,color] using e _ ⟨0,1,rfl⟩
  · rintro _ ⟨r,m,rfl⟩; exact all ..

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
