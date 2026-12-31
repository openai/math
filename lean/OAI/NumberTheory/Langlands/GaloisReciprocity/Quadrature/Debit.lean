module

public import OAI.NumberTheory.Langlands.QuadratureFactor

/-!
# Trace debit

At a target W let B=RW. The certificate projection P sees
B†h where h is the normalized target line. The positive
deficit matrix T=2I−B†B has eigenvalue b on that line's
transfer B†h, so at least b is missing from the trace
of B†B on P. We need only this one-sided argument; avoids
tracking exact projection ranges at limits.
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


namespace Debit

open scoped ComplexOrder

variable {n : ℕ} {I : Type} [Fintype I]

private theorem tr_smul (a : ℝ) (A : Slab n) : tr (a • A) = a * tr A := by
  rw [tr,trace_smul]
  simp [Complex.real_smul,tr]

private theorem tr_add (A B : Slab n) : tr (A+B) = tr A + tr B := by
  rw [tr,trace_add]
  rfl

private theorem tr_sub (A B : Slab n) : tr (A-B) = tr A - tr B := by
  rw [tr,trace_sub]
  rfl

private theorem square {P : Slab n} {x : Column n} {c : ℝ}
    (herm : Pᴴ = P) (idem : P*P=P) (px : P*x=x) (norm : xᴴ * x = c • 1) :
    let D := c • P - x*xᴴ
    Dᴴ * D = c • D := by
  have xp : xᴴ * P = xᴴ := by
    calc
      _ = (P*x)ᴴ := by rw [conjTranspose_mul,herm]
      _ = _ := by rw [px]
  dsimp only
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,herm,conjTranspose_mul,
    conjTranspose_conjTranspose]
  have left : P * (c • P - x*xᴴ) = c • P - x*xᴴ := by
    rw [Matrix.mul_sub,Matrix.mul_smul,idem,← Matrix.mul_assoc,px]
  have right : xᴴ * (c • P - x*xᴴ) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_smul,xp,← Matrix.mul_assoc,norm,Matrix.smul_mul,
      Matrix.one_mul,sub_self]
  rw [Matrix.sub_mul,Matrix.smul_mul,left,Matrix.mul_assoc,right,Matrix.mul_zero,sub_zero]


private theorem missing {P T : Slab n} {x : Column n} {c b : ℝ}
    (herm : Pᴴ = P) (idem : P*P=P)
    (px : P*x=x) (norm : xᴴ * x = c • 1) (pos : 0 < c)
    (nn : (T+T).PosSemidef) (eig : T*x = b • x) :
    b ≤ tr (P*T) := by
  let D := c • P - x*xᴴ
  have sq : Dᴴ * D = c • D := square herm idem px norm
  have low : 0 ≤ tr (D * (T+T) * Dᴴ) :=
    (Complex.nonneg_iff.mp (nn.mul_mul_conjTranspose_same D).trace_nonneg).1
  have low' : 0 ≤ tr (Dᴴ * D * (T+T)) := by
    rwa [tr,trace_mul_cycle D] at low
  rw [sq,Matrix.smul_mul,tr_smul,Matrix.mul_add,tr_add] at low'
  have fee : 0 ≤ tr (D*T) := by
    have := nonneg_of_mul_nonneg_right low' pos
    linarith
  have xx : tr (x*xᴴ) = c := by
    rw [tr,trace_mul_comm,norm,trace_smul,trace_one]
    simp
  have captured : tr (x*xᴴ*T) = b*c := by
    calc
      _ = tr (T*x*xᴴ) := by rw [tr,trace_mul_cycle]; rfl
      _ = _ := by rw [eig,Matrix.smul_mul,tr_smul,xx]
  unfold D at fee
  rw [Matrix.sub_mul,Matrix.smul_mul,tr_sub,tr_smul,captured] at fee
  exact le_of_mul_le_mul_left (by linarith) pos


private theorem positive {B H : Slab n} (nn : H.PosSemidef)
    (gram : B*Bᴴ = 1 + 1 - H) :
    let T := 1 + 1 - Bᴴ * B
    (T+T).PosSemidef := by
  intro T
  have herm : Tᴴ = T := by
    simp [T]
  have transfer : T * Bᴴ = Bᴴ * H := by
    unfold T
    rw [Matrix.sub_mul,Matrix.mul_assoc,gram,Matrix.mul_sub,
      Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,sub_sub_cancel]
  have id : T*Tᴴ + Bᴴ * H * B = T + T := by
    rw [herm,← transfer,Matrix.mul_assoc]
    calc
      _ = T * (T + Bᴴ * B) := by rw [Matrix.mul_add]
      _ = T * (1 + 1) := by rw [show T + Bᴴ * B = 1 + 1 from sub_add_cancel _ _]
      _ = _ := by rw [Matrix.mul_add,Matrix.mul_one]
  rw [← id]
  exact (posSemidef_self_mul_conjTranspose _).add (nn.conjTranspose_mul_mul_same _)


private theorem core {B H P : Slab n} {h : Column n} {b : ℝ}
    (herm : Pᴴ = P) (idem : P*P=P) (nn : H.PosSemidef)
    (gram : B*Bᴴ = 1 + 1 - H)
    (unit : hᴴ*h = 1) (eig : H*h = b • h) (small : b ≤ 1)
    (mem : P * (Bᴴ*h) = Bᴴ*h) :
    tr (B * P * Bᴴ) ≤ 2 * tr P - b := by
  let T := 1 + 1 - Bᴴ*B
  let x := Bᴴ*h
  have bx : B*x = (2-b) • h := by
    rw [show x = Bᴴ*h from rfl,← Matrix.mul_assoc,gram,
      Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,eig,sub_smul,two_smul]
  have norm : xᴴ*x = (2-b) • 1 := by
    rw [show xᴴ = hᴴ*B by simp [x],Matrix.mul_assoc,bx,Matrix.mul_smul,unit]
  have tx : T*x = b • x := by
    unfold T
    rw [Matrix.sub_mul,Matrix.mul_assoc,bx,Matrix.mul_smul,
      show Bᴴ*h=x from rfl,sub_smul,two_smul,Matrix.add_mul,Matrix.one_mul,sub_sub_cancel]
  have low := missing herm idem mem norm (by linarith) (positive nn gram) tx
  have edge : tr (B*P*Bᴴ) = tr (P*(Bᴴ*B)) := by
    rw [← Matrix.mul_assoc]
    unfold tr
    rw [trace_mul_cycle P]
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_one,tr_sub,tr_add,← edge] at low
  linarith


theorem bound {s : Probe I n} {a} (sel : s.Selected a)
    {W P} (target : s.Target a W) (v : s.Valid W P) :
    tr (a.R * W * P * (a.R * W)ᴴ) ≤ 2 * (s.q:ℝ) - s.b.w s.target := by
  rw [← v.trace]
  refine core v.herm v.idem (s.H_pos a) target (s.unit a s.target) (Probe.eig sel) ?_ ?_
  · rw [← s.b.sum]
    exact Finset.single_le_sum (fun i _ => s.b.nonneg i) (Finset.mem_univ _)
  rw [conjTranspose_mul,a.R_herm,Matrix.mul_assoc Wᴴ]
  exact v.holds _ (Probe.target_rel sel)

end Debit

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
