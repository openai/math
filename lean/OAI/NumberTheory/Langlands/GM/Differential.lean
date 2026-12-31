module

public import OAI.NumberTheory.Langlands.GM.Portrait

/-!
# Lie membership via Zariski tangent
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LAG Module

variable {n k : Type} [Field k] [Fintype n] [DecidableEq n]

/-- A tangent at the identity, as derivation. -/
structure Differential (H : Subgroup (Gl n k)) where
  d : coord k H →ₗ[k] k
  leibniz (f g) : d (f * g) = d f * g.val 1 + f.val 1 * d g

variable {H : Subgroup (Gl n k)}

namespace Differential

def matrix (D : Differential H) : M n k :=
  Matrix.of fun i j => D.d ⟨_,(regular_subtype_val.units_val.matrix_elem i j).mem⟩

/-- Differential of a module of a larger subgroup evaluated at the tangent. -/
def eval (D : Differential H)
    {J : Subgroup (Gl n k)} (le : H ≤ J)
    {V : FRep k J} (h : V.Algebraic)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) : M ι k :=
  Matrix.of fun i j => D.d
    ⟨fun x => V.toMatrix b (Subgroup.inclusion le x) i j,
      (((V.algebraic_iff_toMatrix b).mp h).matrix_elem i j |>.comp
        (regular_subtype_val.subtype_mk _)).mem⟩

open Polynomial IsNilpotent

variable [CharZero k]

private theorem entry (N : M n k) (h : IsNilpotent N) (i j : n) :
    ∃ p : k[X], p.coeff 1 = N i j ∧ ∀ t, p.eval t = exp (t • N) i j := by
  obtain ⟨d,h⟩ := h
  refine ⟨∑ a ∈ Finset.range (d+2),
      monomial a (((a.factorial : ℚ)⁻¹) • (N^a) i j), ?_, ?_⟩
  · simp [Polynomial.finsetSum_coeff, coeff_monomial]
  · intro t
    have ht : (t • N) ^ (d+2) = 0 := by rw [smul_pow,pow_add N,h,zero_mul,smul_zero]
    simp only [exp_eq_sum ht, eval_finsetSum, eval_monomial, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_pow,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
      mul_comm (t^a),smul_mul_assoc]

private theorem on_curve (c : k → H) (N : M n k) (h : IsNilpotent N)
    (e : ∀ t, exp (t • N) = (c t).val.val) :
    ∃ D : Differential H, ∀ (f : coord k H) (p : k[X]),
      (∀ t, p.eval t = f.val (c t)) → D.d f = p.coeff 1 := by
  have build (f : coord k H) : ∃ p : k[X], ∀ t, p.eval t = f.val (c t) := by
    refine regular_subgl_induction
      (P := fun f => ∃ p : k[X], ∀ t, p.eval t = f (c t))
      ?_ ?_ ?_ ?_ ?_ (regular_iff_mem.mpr f.property)
    · exact fun a => ⟨C a,fun _ => eval_C⟩
    · intro i j
      obtain ⟨p,_,g⟩ := entry N h i j
      exact ⟨p,fun t => by rw [g,e]⟩
    · intro i j
      obtain ⟨p,_,g⟩ := entry _ h.neg i j
      refine ⟨p,fun t => ?_⟩
      have inv : exp (-(t • N)) = (c t).val⁻¹.val :=
        left_inv_eq_right_inv (h.smul t).exp_neg_mul_exp_self (by rw [e]; simp)
      rw [g,smul_neg,inv]
    · rintro a b ⟨p,hp⟩ ⟨q,hq⟩
      exact ⟨p+q,fun t => by simp [hp,hq]⟩
    · rintro a b ⟨p,hp⟩ ⟨q,hq⟩
      exact ⟨p*q,fun t => by simp [hp,hq]⟩
  choose p ep using build
  have ec : c 0 = 1 := Subtype.ext (Units.ext (by simp [← e]))
  have ez (f) : (p f).coeff 0 = f.val 1 := by
    rw [coeff_zero_eq_eval_zero,ep,ec]
  let d : coord k H →ₗ[k] k := {
    toFun f := (p f).coeff 1
    map_add' f g := by
      have h : p (f+g) = p f + p g := Polynomial.funext fun _ => by
        rw [eval_add,ep,ep,ep]; rfl
      rw [h,coeff_add]
    map_smul' a f := by
      have h : p (a • f) = C a * p f := Polynomial.funext fun _ => by
        rw [eval_mul,eval_C,ep,ep]; rfl
      rw [h,coeff_C_mul]; rfl }
  have leib (f g) : d (f*g) = d f * g.val 1 + f.val 1 * d g := by
    change (p _).coeff 1 = _
    have h : p (f*g) = p f * p g := Polynomial.funext fun _ => by
      rw [eval_mul,ep,ep,ep]; rfl
    rw [h,coeff_mul,← ez,← ez]
    rw [show Finset.antidiagonal (1 : ℕ) = {(1,0),(0,1)} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
  exact ⟨⟨d,leib⟩,fun f q eq =>
    congrArg (fun q : k[X] => q.coeff 1)
      (Polynomial.funext fun t => (ep f t).trans (eq t).symm)⟩

end Differential

variable [PeriodRings] [LocalWDData]
  {p : ℕ} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {v : Convention K p} {B : Subfield (QpBar p)}
  {J : Subgroup (Gl n (QpBar p))} {q : AbsGal K →* J}

/-- N is in Lie(H); and evaluating N (applying the tangent derivation
to matrix coefficients) gives the module monodromy matrix. -/
theorem Portrait.lie (P : Portrait v B q) :
    ∃ D : Differential (idComp (QpBar p) J), D.matrix = P.N ∧
      ∀ (V : FRep (QpBar p) J) (h : V.Algebraic)
        {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι (QpBar p) V),
        D.eval idComp_le h b = mon _ (P.basis h b) := by
  let c (t) : idComp (QpBar p) J := ⟨_,P.exp_mem t⟩
  obtain ⟨D,e⟩ := Differential.on_curve c P.N P.nilpotent P.exp_curve
  refine ⟨D,Matrix.ext fun i j => ?_,?_⟩
  · obtain ⟨f,ef,g⟩ := Differential.entry _ P.nilpotent i j
    exact (e _ f fun t => by exact (g t).trans (Matrix.ext_iff.mpr (P.exp_curve t) i j)).trans ef
  · intro V h ι _ _ b
    ext i j
    obtain ⟨f,ef,g⟩ := Differential.entry _ (mon_nil _ (P.basis h b)) i j
    exact (e _ f fun t => by
      exact (g t).trans (Matrix.ext_iff.mpr (P.eval_exp h b t) i j)).trans ef

end OAI.NumberTheory.Langlands.GM
