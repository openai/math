module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature.Test

/-!
# Sign cancellation in a pair of tests
-/

@[expose] public section

noncomputable section

open Function Matrix
open scoped BigOperators ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature


variable {n : ℕ}

theorem gram_diag (W : Slab n) (j) :
    (gram W j j).re = ∑ k, ‖W j k‖^2 := by
  simp only [gram,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re]

theorem gram_pos (W : Slab n) (j) : 0 < 1 + (gram W j j).re := by
  rw [gram_diag]
  exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem factor_pos (W : Slab n) (j) : 0 < factor W j := inv_pos.mpr (gram_pos _ _)

theorem trace_single (A : Matrix Unit Unit ℂ) : A.trace = A () () := by simp [trace]

theorem atom_tr (W P : Slab n) (j) :
    tr (atom W j * P) = ((W * P * Wᴴ) j j).re := by
  rw [tr,atom,Matrix.mul_assoc,trace_mul_comm,trace_single]
  rfl


theorem atom_pair (W : Slab n) (j k) :
    tr (atom W j * atom W k) = ‖gram W j k‖^2 := by
  rw [atom_tr,atom,← Matrix.mul_assoc,Matrix.mul_assoc]
  rw [show rowAt W k * Wᴴ = (W * (rowAt W k)ᴴ)ᴴ by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]]
  rw [Matrix.mul_apply,Fintype.sum_unique,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rfl


/-- Sign-mean ⟨S,S⟩. -/
def loadSq (p : Panel n) (W : Slab n) :=
  ∑ j, ∑ k, factor W j * factor W k * p.miss j k (-gram W j k)

/-- Upper bound for sign-mean ⟨S,F⟩. -/
def allowance (p : Panel n) (W P : Slab n) :=
  ∑ j, factor W j * (p.M + p.error j + ((W * P * Wᴴ) j j).re)

namespace Table

open Real

def S (g : Table n) (W : Slab n) (r : ℝ) := ∑ j, g.D W r j

variable {g : Table n} {W P : Slab n} {p : Panel n}

theorem ff (fits : g.Fits p W P) (idem : P*P=P) :
    g.pair g.F g.F = p.R + tr P := by
  simp only [F,map_add,LinearMap.add_apply,fits.ee,fits.em, fits.mm,label,idem]
  rw [g.symm (g.M _) g.E, fits.em]
  ring

/-- Generic sign cancellation, for vectors r-even and r-odd. -/
private theorem cancel (g : Table n) (u x v y : g.V) (a b : ℝ) :
    (g.pair (a • (u + √2 • x)) (b • (v + √2 • y)) +
     g.pair (a • (u + -√2 • x)) (b • (v + -√2 • y))) / 2 =
    a*b * (g.pair u v + 2 * g.pair x y) := by
  simp only [map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination a*b*g.pair x y * Real.sq_sqrt (by norm_num : (0:ℝ)≤2)


private theorem reorder (g : Table n) (W r j) :
    g.D W r j = factor W j • ((g.U j + g.M (some j)) + r • g.X j) := by
  rw [D,add_right_comm]

private theorem dd (fits : g.Fits p W P) (j k) :
    (g.pair (g.D W √2 j) (g.D W √2 k) +
     g.pair (g.D W (-√2) j) (g.D W (-√2) k)) / 2 =
      factor W j * factor W k * p.miss j k (-gram W j k) := by
  simp_rw [reorder]
  rw [cancel]
  congr 1
  simp only [map_add,LinearMap.add_apply,fits.uu,fits.um,fits.mm,fits.xx,label,atom_pair]
  rw [g.symm (g.M _) (g.U _),fits.um,Panel.miss,map_neg,mul_neg,Complex.neg_re,norm_neg]
  ring

private theorem df (fits : g.Fits p W P) (j) :
    (g.pair (g.D W √2 j) g.F + g.pair (g.D W (-√2) j) g.F) / 2 ≤
      factor W j * (p.M + p.error j + ((W * P * Wᴴ) j j).re) := by
  refine le_trans (b := factor W j * g.pair (g.U j + g.M (some j)) g.F) ?_ ?_
  · apply le_of_eq
    simp only [D,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  apply mul_le_mul_of_nonneg_left _ (factor_pos _ _).le
  simp only [F,map_add,LinearMap.add_apply,fits.um,fits.mm,label,atom_tr]
  rw [g.symm (g.M _) g.E,fits.em]
  linarith [fits.ue j]


private theorem square (g : Table n) (f : Fin n → g.V) :
    g.pair (∑ i, f i) (∑ i, f i) = ∑ j, ∑ k, g.pair (f j) (f k) := by
  rw [map_sum g.pair, LinearMap.sum_apply]
  simp only [map_sum]

theorem load (fits : g.Fits p W P) :
    (g.pair (g.S W √2) (g.S W √2) + g.pair (g.S W (-√2)) (g.S W (-√2))) / 2 =
      loadSq p W := by
  rw [S,S,square,square,loadSq]
  simp only [← Finset.sum_add_distrib, Finset.sum_div, dd fits]

theorem budget (fits : g.Fits p W P) :
    (g.pair (g.S W √2) g.F + g.pair (g.S W (-√2)) g.F) / 2 ≤ allowance p W P := by
  simp only [S,map_sum,LinearMap.sum_apply,← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_le_sum (fun j _ => df fits j)

end Table

end OAI.NumberTheory.Langlands.GaloisReciprocity.Quadrature
