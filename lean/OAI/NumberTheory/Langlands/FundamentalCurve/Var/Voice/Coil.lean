module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Fund
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Fan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.AuxPath

/-!
# Expansion coil: fan and phase
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
namespace Voice

structure Coil (V : Voice D) (J : Shape) (δ : ℝ) (n : ℕ) where
  B : Shape
  k : Comb B
  e : B.pos ≃ J.pos × Fin n
  hn : 0 < n
  hδ : 0 < δ
  u : M.Mat
  rate : V.Rate (δ/n) u

lemma Regulated.coil (v : V.Regulated) (J : Shape) (hδ : 0 < δ) (hn : 0 < n) :
    Nonempty (V.Coil J δ n) := by
  obtain ⟨B,k,⟨e⟩⟩ := exists_comb (J.pos × Fin n)
  obtain ⟨u,r⟩ := v.rate (show 0 < δ/(n:ℝ) from by positivity)
  exact ⟨⟨B,k,e,hn,hδ,u,r⟩⟩

namespace Coil
variable (c : V.Coil J δ n) {ι : Type}

abbrev R := M.fan c.e

lemma fan : c.Rᴴ * c.R = M.eye _ := M.fan_isometry _ c.hn

open Classical in
def P : M.Sq J.pos := diagonal fun _ => c.u

lemma phase : c.P * c.Pᴴ = M.eye _ := by
  classical
  rw [P,diagonal_conjTranspose,diagonal_mul_diagonal]
  simp [c.rate.unit,M.eye_eq]

lemma phase' : c.Pᴴ * c.P = M.eye _ := by
  have h := M.coisometry (U := c.Pᴴ) (by simpa using c.phase)
  simpa using h

def col (i) := (c.e i).1

lemma splitR (g : J.pos → ι) : M.Split (g ∘ c.col) g c.R := by
  intro i j h
  erw [R,M.fan_apply,M.split_eye g _ _ h,smul_zero]

lemma splitP (g : J.pos → ι) : M.Split g g c.P := by
  classical
  intro i j h
  simp [P, ne_of_apply_ne g h]

lemma card : Fintype.card c.B.pos = Fintype.card J.pos * n := by
  rw [Fintype.card_congr c.e,Fintype.card_prod,Fintype.card_fin]

include c in
lemma nr : 0 < (n:ℝ) := by exact_mod_cast c.hn

def beam (F : M.Rect ι J.pos) := M.linkMat F (Real.sqrt δ) c.P * c.Rᴴ

lemma restrict {ι' : Type} (f : ι' → ι) (F : M.Rect ι J.pos) :
    (c.beam F).submatrix f id = c.beam (F.submatrix f id) := rfl

lemma point (F : M.Rect ι J.pos) (i : c.B.pos) :
    M.point (c.beam F) i =
      Real.sqrt (δ/n) • (M.point F (c.col i) * M.twin c.u) := by
  classical
  rw [beam,ModeAlg.linkMat,R,ModeAlg.fan,conjTranspose_smul,conjTranspose_conjTranspose,
    Matrix.smul_mul,Matrix.mul_smul,M.mul_entry,P,star_trivial,smul_smul,← div_eq_mul_inv,
    ← Real.sqrt_div c.hδ.le]
  ext a b : 1
  simp [ModeAlg.point,pick,col]
  rw [Matrix.mul_apply,Fintype.sum_unique]
  rfl

lemma invoice (hx : D.Legal m X) (ht : D.Formula T) (F : M.Rect m.A.pos J.pos) (a b) :
    V.taxes X (c.beam F) (δ/n*a) (δ/n*b) T = δ * V.taxes X F a b T := by
  rw [taxes,← c.e.symm.sum_comp,Fintype.sum_prod_type,taxes,Finset.mul_sum]
  simp_rw [c.point,c.rate.scale hx ht,col,Equiv.apply_symm_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      mul_div_cancel₀ _ c.nr.ne']

end Coil
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
