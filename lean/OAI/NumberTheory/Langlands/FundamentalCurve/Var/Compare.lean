module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Contract
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Quote

/-!
# Gram comparison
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
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
lemma ModeAlg.PD.factor {x : M.Rect ι κ} {y : M.Rect ι C}
    (hx : M.PD (x*xᴴ)) (h : M.PSD (x*xᴴ - y*yᴴ)) :
    ∃ W, y = x*W ∧ M.PSD (M.eye _ - W*Wᴴ) := by
  let z := xᴴ * M.inv (x*xᴴ)
  have e : x*z = M.eye _ := by rw [← Matrix.mul_assoc, hx.mul_inv_eye]
  have t : (z*x).IsHermitian := by
    simp [Matrix.IsHermitian,z,hx.inv.hermitian.eq,Matrix.mul_assoc]
  have d : z*x*(z*x)ᴴ = z*x := by
    rw [t.eq, ← Matrix.mul_assoc, Matrix.mul_assoc z x z, e, M.mul_eye]
  refine ⟨z*y, by rw [← Matrix.mul_assoc,e,M.eye_mul], ?_⟩
  refine ModeAlg.PSD.trans (Y := z*x) ?_ ?_
  · have a := h.sandwich z
    rw [ModeAlg.sandwich_apply,Matrix.mul_sub,Matrix.sub_mul] at a
    rw [← d]
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using a
  · have a := M.psd_gram (M.eye _ - z*x)
    rwa [conjTranspose_sub, M.conjTranspose_eye, Matrix.mul_sub, M.mul_eye, Matrix.sub_mul,
      d, M.eye_mul, t.eq, sub_self, sub_zero] at a

omit [Fintype ι] in
lemma gram_cols (x : M.Rect ι κ) (y : M.Rect ι C) :
    (fromCols x y)*(fromCols x y)ᴴ = x*xᴴ + y*yᴴ := by
  ext i j : 1
  simp [mul_apply,Fintype.sum_sum_type]

namespace Parlor

variable [MetricSpace L] [RankMetric L]
variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable {x : M.Rect ι κ} {y : M.Rect ι C}

theorem Quoted.compare (v : V.Resident) (seen : P.Seen α)
    (q : P.Quoted x α K)
    (hx : M.PD (x*xᴴ)) (h : M.PSD (x*xᴴ - y*yᴴ)) :
    ∃ l, P.Quoted y α l ∧ l ≤ K := by
  obtain ⟨J,_,⟨e⟩⟩ := exists_comb κ
  have E : x.submatrix id e * (x.submatrix id e)ᴴ = x*xᴴ := by
    rw [conjTranspose_submatrix,submatrix_mul_equiv]; rfl
  rw [← E] at hx h
  obtain ⟨W,rfl,p⟩ := hx.factor h
  exact ofBound (fun _ => contract_shape v seen (q.equiv e) p)

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
