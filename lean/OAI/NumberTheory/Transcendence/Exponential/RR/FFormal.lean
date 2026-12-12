module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FParallel
public import OAI.NumberTheory.Transcendence.Curves.Integrals.HolMat
public import OAI.NumberTheory.Transcendence.Shared.AnalyticMatrix

/-!
# Formal parallel matrix and its inverse

Both given by evaluating formal holonomy, using also the dual
system. Any solution in power series factors through this one.
Analytic interpretation by Taylor expansion.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker
open PowerSeries

variable {k α I : Type} [Field k]
  [Fintype α] [Fintype I] [DecidableEq I]
  {r : ℕ} {M : α → Matrix I I k}

def dual (M : α → Matrix I I k) : α → Matrix I I k :=
  fun i => -(M i)ᵀ

namespace Stops

omit [Fintype α] in
lemma dual_stops (h : Stops M r) : Stops (dual M) r := by
  have aux (l : List α) : (l.map (dual M)).prod =
      ((-1 : k)^l.length) • (l.reverse.map M).prodᵀ := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih]
      simp [pow_succ, dual]
  intro l hl
  rw [aux, h _ (by simpa)]
  simp

variable {l : Line k} {A : Cover l} (ω : α → Ω[A⁄k])

section
variable {K K' : Type} [Field K] [Field K'] {σ : k →+* K}

/-- Formal fundamental matrix. -/
def fore (h : Stops M r) (p : A.Pt σ) : Matrix I I K⟦X⟧ :=
  h.subst (C.comp σ) (A.holSeries ω r p)

/-- Its inverse. -/
def back (h : Stops M r) (p : A.Pt σ) : Matrix I I K⟦X⟧ :=
  (h.dual_stops.fore ω p)ᵀ

variable (h : Stops M r) (p : A.Pt σ)

lemma map_fore (τ : K →+* K') :
    (h.fore ω p).map (PowerSeries.map τ) = h.fore ω (p.map τ) := by
  rw [fore, ← subst_map, A.map_holSeries, fore]
  rw [show (PowerSeries.map τ).comp (C.comp σ) = C.comp (τ.comp σ) by ext1; simp]

lemma map_back (τ : K →+* K') :
    (h.back ω p).map (PowerSeries.map τ) = h.back ω (p.map τ) := by
  rw [back, back, ← map_fore]
  rfl

lemma constant_fore : (h.fore ω p).map constantCoeff = 1 := by
  rw [fore, ← subst_map, Cover.holSeries, FormalHol.constantCoeff_frame, map_one]

lemma constant_back : (h.back ω p).map constantCoeff = 1 := by
  change ((h.dual_stops.fore ω p).map constantCoeff)ᵀ = _
  rw [constant_fore, transpose_one]

lemma map_fore_eq {σ' : k →+* K'} (p' : A.Pt σ') (τ : K →+* K')
    (he : τ.comp σ = σ') (hp : ∀ x, τ (p x) = p' x) :
    (h.fore ω p).map (PowerSeries.map τ) = h.fore ω p' := by
  subst σ'
  rw [map_fore, show p.map τ = p' from Sol.ext hp]

lemma map_back_eq {σ' : k →+* K'} (p' : A.Pt σ') (τ : K →+* K')
    (he : τ.comp σ = σ') (hp : ∀ x, τ (p x) = p' x) :
    (h.back ω p).map (PowerSeries.map τ) = h.back ω p' := by
  subst σ'
  rw [map_back, show p.map τ = p' from Sol.ext hp]

/-- Local expansion of connection form. -/
def form (M : α → Matrix I I k) (p : A.Pt σ) : Matrix I I K⟦X⟧ :=
  ∑ i, A.taylor p (A.ω.symm (ω i)) • (M i).map (C.comp σ)

omit [Fintype I] [DecidableEq I] in
lemma dual_form : form ω (dual M) p = -(form ω M p)ᵀ := by
  ext i j : 1
  simp [dual, form, Matrix.sum_apply]

omit [DecidableEq I] in
lemma deriv_mul (U V : Matrix I I K⟦X⟧) :
    (U * V).map (PowerSeries.derivative (R := K)) = U.map (PowerSeries.derivative (R := K)) * V + U * V.map (PowerSeries.derivative (R := K)) := by
  ext i j : 1
  simp [Matrix.mul_apply, Derivation.leibniz, Finset.sum_add_distrib, add_comm, mul_comm]

variable [CharZero K]

lemma deriv_fore :
    (h.fore ω p).map (PowerSeries.derivative (R := K)) = form ω M p * h.fore ω p := by
  let v := fun i => A.taylor p (A.ω.symm (ω i))
  have d (w : Word α r) :
      PowerSeries.derivative (R := K) (A.holSeries ω r p w) = rhs v (A.holSeries ω r p) w := by
    have hF : FormalHol.Flat v (A.holSeries ω r p) := FormalHol.flat_frame _
    rcases w with ⟨(_|⟨a,l⟩), hw⟩
    · simpa using hF.deriv_nil
    · rw [rhs_cons _ _ _ _ hw, hF.deriv_cons _ _ hw]
  rw [fore, form, ← subst_rhs]
  ext i j : 1
  simp [subst_apply, Matrix.sum_apply, Derivation.leibniz, d, mul_comm, v]

lemma deriv_back :
    (h.back ω p).map (PowerSeries.derivative (R := K)) = -(h.back ω p * form ω M p) := by
  change ((h.dual_stops.fore ω p).map (PowerSeries.derivative (R := K)))ᵀ = _
  rw [deriv_fore, dual_form, transpose_mul, transpose_neg, transpose_transpose, Matrix.mul_neg]
  rfl

lemma back_solution {G : Matrix I I K⟦X⟧}
    (hG : G.map (PowerSeries.derivative (R := K)) = form ω M p * G) :
    h.back ω p * G = (G.map constantCoeff).map C := by
  have d : (h.back ω p * G).map (PowerSeries.derivative (R := K)) = 0 := by
    rw [deriv_mul, hG, deriv_back, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have u : (h.back ω p * G).map constantCoeff = G.map constantCoeff := by
    rw [Matrix.map_mul, constant_back, Matrix.one_mul]
  ext i j : 1
  rw [map_apply]
  exact derivative.ext (by rw [derivative_C]; exact congrFun (congrFun d i) j)
    (by rw [constantCoeff_C]; exact congrFun (congrFun u i) j)

lemma back_fore : h.back ω p * h.fore ω p = 1 := by
  rw [h.back_solution _ _ (h.deriv_fore _ _), constant_fore]
  simp

lemma fore_back : h.fore ω p * h.back ω p = 1 :=
  mul_eq_one_comm.mp (h.back_fore _ _)

lemma factor {G : Matrix I I K⟦X⟧}
    (hG : G.map (PowerSeries.derivative (R := K)) = form ω M p * G) :
    G = h.fore ω p * (G.map constantCoeff).map C := by
  rw [← h.back_solution _ _ hG, ← Matrix.mul_assoc, fore_back, Matrix.one_mul]

end

/-- Entrywise version (cf. `MumfordTate.L.matSeries_mul`). -/
lemma taylorSeries_Mmul {m n o : Type} [Fintype n] {x : ℂ}
    (f : ℂ → Matrix m n ℂ) (g : ℂ → Matrix n o ℂ)
    (hf : ∀ i j, AnalyticAt ℂ (fun z => f z i j) x)
    (hg : ∀ i j, AnalyticAt ℂ (fun z => g z i j) x)
    {F : Matrix m n ℂ⟦X⟧} {G : Matrix n o ℂ⟦X⟧}
    (htf : ∀ i j, taylorSeries x (fun z => f z i j) = F i j)
    (htg : ∀ i j, taylorSeries x (fun z => g z i j) = G i j) (i j) :
    taylorSeries x (fun z => (f z * g z) i j) = (F * G) i j := by
  simp_rw [Matrix.mul_apply, ← htf, ← htg, ← taylorSeries_fun_mul (hf _ _) (hg _ _)]
  exact taylorSeries_fun_sum (fun _ _ => (hf _ _).mul (hg _ _))

variable {σ : k →+* ℂ} (h : Stops M r)
  (x : U (l.poles σ)) (p : A.Fiber σ x)
include h

lemma analytic_fore (i j) :
    AnalyticAt ℂ (fun z => parallel ω M (A.lift (direct x (toU _ z)) p) i j) x := by
  simp_rw [h.parallel_eq (σ := σ) ω, subst_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun w _ =>
    (A.analytic_directHol ω r x p (by simp) w).mul analyticAt_const

lemma taylor_fore (i j) :
    taylorSeries x (fun z => parallel ω M (A.lift (direct x (toU _ z)) p) i j) =
      h.fore ω p.val i j := by
  simp_rw [h.parallel_eq (σ := σ) ω, fore, subst_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have ha := A.analytic_directHol ω r x p (t := x) (by simp)
  rw [taylorSeries_fun_sum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    change taylorSeries x (fun z => A.directHol ω r x p z w * _) = _
    rw [taylorSeries_fun_mul (ha _) analyticAt_const, taylorSeries_const, A.taylor_directHol]
    rfl
  exact fun w _ => (ha w).mul analyticAt_const

lemma analytic_back (i j) :
    AnalyticAt ℂ (fun z => parallel ω M (A.lift (direct x (toU _ z)) p).symm i j) x :=
  analyticAt_GL_inv (fun z =>
    ⟨_, _, h.parallel_mul ω (A.lift (direct x (toU _ z)) p), mul_eq_one_comm.mp (h.parallel_mul ..)⟩)
    (h.analytic_fore ω x p) i j

lemma taylor_back (i j) :
    taylorSeries x (fun z => parallel ω M (A.lift (direct x (toU _ z)) p).symm i j) =
      h.back ω p.val i j := by
  let G := of fun i j => taylorSeries x (fun z =>
    parallel ω M (A.lift (direct x (toU _ z)) p).symm i j)
  have fg : h.fore ω p.val * G = 1 := by
    ext i j : 1
    rw [← taylorSeries_Mmul _ _ (h.analytic_fore ω x p) (h.analytic_back ω x p)
      (h.taylor_fore ω x p) (G := G) (fun _ _ => rfl)]
    simp_rw [h.parallel_mul (σ := σ) ω, taylorSeries_const, Matrix.one_apply]
    simp [apply_ite C]
  change G i j = _
  rw [left_inv_eq_right_inv (h.back_fore ..) fg]

end Stops

end OAI.NumberTheory.Transcendence.Exponential.RR.F
