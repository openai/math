module

public import OAI.NumberTheory.ShaAV.Polar.Family
public import OAI.NumberTheory.ShaAV.Polar.Span
import OAI.NumberTheory.ShaAV.Polar.FormsDet
import OAI.NumberTheory.ShaAV.Smooth.DPol

/-!
# Certificates for transversality

That a given point isn't a bad zero can be witnessed by nonvanishing of
a section, or by nonvanishing of a gradient minor in an affine chart.
We include the chart coordinate in the latter certificate. Control the
degrees as forms and in the parameters separately.
-/

namespace SAV.Polar.Family

noncomputable section

open MvPolynomial
open scoped Matrix

variable {X : PV} {S T : Type} {d : ℕ} (F : Family X S T d) [Fintype T]
variable (E : Equations X)

def row (a : S × T → ℂ) (i : X.ι) : Option (E.ι ⊕ S) → MvPolynomial X.ι ℂ
  | none => MvPolynomial.X i
  | some (.inl e) => E.f e
  | some (.inr j) => F.P a j

def rowDeg (S : Type) (d : ℕ) : Option (E.ι ⊕ S) → ℕ
  | none => 1
  | some (.inl e) => E.degree e
  | some (.inr _) => d

lemma row_hom (a i t) : (F.row E a i t).IsHomogeneous (rowDeg E S d t) := by
  rcases t with _ | (e | j)
  · exact isHomogeneous_X ℂ i
  · exact E.hom e
  · exact F.hom a j

def jac (a : S × T → ℂ) (i : X.ι) (x : X) : Matrix (Option (E.ι ⊕ S)) X.ι ℂ :=
  .of fun t k => eval (X.coord x) (pderiv k (F.row E a i t))

lemma jac_poly (i x t k) :
    Poly 1 (fun a => F.jac E a i x t k) := by
  rcases t with _ | (e | j) <;> simp only [jac, Matrix.of_apply, row]
  · exact Poly.const _
  · exact Poly.const _
  · simp only [pderiv_P]
    exact Poly.affine _ _ _

lemma jac_form (a i t k) :
    (fun x => F.jac E a i x t k) ∈ X.forms (rowDeg E S d t - 1) :=
  X.mem_forms.mpr ⟨_, (F.row_hom E a i t).pderiv, funext fun _ => X.ev_apply ..⟩

lemma jac_ker (a i x v) :
    F.jac E a i x *ᵥ v = 0 ↔
      v ∈ X.tangent x i ∧ ∀ j, dPol (F.P a j) (X.coord x) v = 0 := by
  have happly (t) : (F.jac E a i x *ᵥ v) t = dPol (F.row E a i t) (X.coord x) v := by
    simp [Matrix.mulVec, dotProduct, jac, dPol_apply, mul_comm]
  simp [Option.forall, Sum.forall, funext_iff, happly, row, E.test, dPol_X, and_assoc]

lemma jac_test (a i x) :
    (∀ v ∈ X.tangent x i, (∀ j, dPol (F.P a j) (X.coord x) v = 0) → v = 0) ↔
      ∃ r, ((F.jac E a i x).submatrix r id).det ≠ 0 := by
  simp only [← minor_test, F.jac_ker, and_imp]

/-- At each good pair of parameter and point, a test detects goodness. -/
public theorem detect (B : ℕ) (hB : ∀ e, E.degree e ≤ B) {a x} (h : F.GoodAt a x) :
    ∃ k ≤ d + 1 + Fintype.card X.ι * (B + d),
      ∃ g : (S × T → ℂ) → X → ℂ, (∀ b, g b ∈ X.forms k) ∧
        (∀ y, Poly (Fintype.card X.ι + 1) (fun b => g b y)) ∧
        g a x ≠ 0 ∧ ∀ b y, g b y ≠ 0 → F.GoodAt b y := by
  by_cases hz : ∀ j, eval (X.coord x) (F.P a j) = 0
  · obtain ⟨i, hi, hi'⟩ := h hz
    obtain ⟨r, hr⟩ := (F.jac_test E a i x).mp hi'
    let M b y := (F.jac E b i y).submatrix r id
    refine ⟨1 + ∑ l, (rowDeg E S d (r l) - 1), ?_,
      fun b y => X.coord y i * (M b y).det, fun b => ?_, fun y => ?_,
      mul_ne_zero hi hr, fun b y hy _ => ?_⟩
    · have he (t) : rowDeg E S d t - 1 ≤ B + d := by
        rcases t with _ | (e | j)
        · simp [rowDeg]
        · exact (Nat.sub_le _ _).trans ((hB e).trans (Nat.le_add_right ..))
        · exact (Nat.sub_le _ _).trans (Nat.le_add_left ..)
      refine add_le_add (Nat.le_add_left ..) ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun l _ => he (r l))
    · exact X.mul_mem (X.var_mem i)
        (X.forms_det_mem (M b) (fun l c => F.jac_form E b i (r l) c))
    · have hd := Poly.det (fun b => M b y) (fun l c => F.jac_poly E i y (r l) c)
      exact (hd.mono (by simp)).const_mul _
    · obtain ⟨hi', hd⟩ := mul_ne_zero_iff.mp hy
      exact ⟨i, hi', (F.jac_test E b i y).mpr ⟨r, hd⟩⟩
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    refine ⟨d, by omega, fun b => X.ev (F.P b j),
      fun b => X.ev_mem (F.hom b j), fun y => ?_, ?_, ?_⟩
    · simp only [X.ev_apply, F.eval_P]
      exact (Poly.affine _ _ _).mono (by omega)
    · simpa only [X.ev_apply] using hj
    · intro b y hy hz
      exact (hy ((X.ev_apply ..).trans (hz j))).elim

end
end SAV.Polar.Family
