module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization
public import Mathlib.RingTheory.Norm.Transitivity
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

/-!
# Centered specialization

Taking either the archimedean or p-adic absolute value on the algebraic
numbers, real log absolute value minus its conjugate mean kills p. So
it gives a valid specialization of Log. The mean is expressed using
the norm down to the rationals; its well-definedness follows from a
minimal-polynomial expression for the norm.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms

section Center
variable {E : Type} [NormedField E] [CharZero E]

/-- Mean log absolute value over conjugates. -/
public def logMean (x : E) : ℝ :=
  Real.log ‖((minpoly ℚ x).aroots E).prod‖ / (minpoly ℚ x).natDegree

/-- Centered log absolute value. -/
@[expose] public def logCentered (x : E) : ℝ :=
  Real.log ‖x‖ - logMean x

variable [IsAlgClosed E]

open IntermediateField

public lemma logMean_apply {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) (x : F) :
    logMean (i x) =
      Real.log ‖algebraMap ℚ E (Algebra.norm ℚ x)‖ / Module.finrank ℚ F := by
  have hne : (Module.finrank ℚ⟮x⟯ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [logMean, minpoly.algHom_eq i i.injective, Algebra.norm_eq_prod_roots E (IsAlgClosed.splits _),
    ← Module.finrank_mul_finrank ℚ ℚ⟮x⟯, Nat.cast_mul,
    adjoin.finrank (Algebra.IsIntegral.isIntegral x), norm_pow, Real.log_pow,
    mul_comm _ (Real.log _), mul_div_mul_right _ _ hne]

private lemma logMean_mul_aux {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logMean (i x * i y) = logMean (i x) + logMean (i y) := by
  rw [← map_mul, logMean_apply, logMean_apply, logMean_apply, map_mul, map_mul,
    norm_mul, Real.log_mul, add_div]
  all_goals simp [Algebra.norm_eq_zero_iff, hx, hy]

public lemma logMean_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logMean (x*y) = logMean x + logMean y := by
  let F := ℚ⟮x,y⟯
  have := finiteDimensional_adjoin_pair ax.isIntegral ay.isIntegral
  let x' : F := ⟨x, subset_adjoin ℚ _ (by simp)⟩
  let y' : F := ⟨y, subset_adjoin ℚ _ (by simp)⟩
  exact logMean_mul_aux F.val (x := x') (y := y')
    (fun h => hx (congrArg Subtype.val h)) (fun h => hy (congrArg Subtype.val h))

public lemma logCentered_rat (q : ℚ) : logCentered (algebraMap ℚ E q) = 0 := by
  have h := logMean_apply (Algebra.ofId ℚ E) q
  rw [logCentered, show logMean (algebraMap ℚ E q) = _ from h]
  simp

public lemma logCentered_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logCentered (x*y) = logCentered x + logCentered y := by
  rw [logCentered, norm_mul, Real.log_mul (by simpa) (by simpa), logMean_mul hx hy ax ay,
    logCentered, logCentered]
  ring

end Center

variable {p : ℕ} [hp : Fact p.Prime]

open PadicComplex

/-- A logarithm tagged with its membership in the rational log ring.
This includes `log 0 = 0`. -/
@[expose] public def logElt (x : ℂ_[p]) (hx : IsAlgebraic ℚ x) : logRing p ℚ :=
  ⟨log x, by
    by_cases h : x = 0
    · rw [h, log_zero]
      exact zero_mem _
    · exact Algebra.subset_adjoin ⟨x, h, hx, rfl⟩⟩

/-- Specialize along a homomorphism on an algebraic field of numbers,
given as a plain function additive on nonzero products. -/
public lemma specialize_field (hs : Specialization) {L : Type} [Field L] (j : L →+* ℂ_[p])
    {A : Type} [Field A] [CharZero A] (f : L → A)
    (hf : ∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) (hfp : f p = 0) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] A, ∀ x : L, x ≠ 0 → ∀ h, φ (logElt (j x) h) = f x := by
  have := j.charZero
  have ne (x : Lˣ) : j x ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  let g : Additive Lˣ →+ ℂ_[p] := AddMonoidHom.mk' (fun x => log (j x.toMul)) (by
    intro x y
    change log (j (_ * _)) = _
    rw [map_mul, log_mul (ne _) (ne _)])
  let h : Additive Lˣ →+ A := AddMonoidHom.mk' (fun x => f x.toMul)
    (fun x y => hf _ _ x.toMul.ne_zero y.toMul.ne_zero)
  have hk (x) (hx : g x = 0) : h x = 0 := by
    obtain ⟨n, hn, z, hz⟩ := (log_eq_zero (ne x.toMul)).mp hx
    let t : Additive Lˣ := .ofMul (Units.mk0 (p : L) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    have he : n • x = z • t := by
      change x.toMul ^ n = t.toMul ^ z
      apply Units.ext
      apply j.injective
      simpa [t] using hz
    have hh := congrArg h he
    rw [map_nsmul, map_zsmul, show h t = 0 from hfp, smul_zero, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨φ, hφ⟩ := hs p ℚ isAlgebraic_algebraMap g h hk
  exact ⟨φ, fun x hx ha => hφ (.ofMul (Units.mk0 x hx))
    ⟨j x, (map_ne_zero _).mpr hx, ha, rfl⟩⟩

/-- Specialize to centered log absolute value on any algebraically
closed normed field of characteristic zero. -/
public lemma specialize_centered (hs : Specialization) {E : Type} [NormedField E]
    [CharZero E] [IsAlgClosed E] (j : algebraicClosure ℚ E →+* ℂ_[p]) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : algebraicClosure ℚ E, x ≠ 0 →
      ∀ h, φ (logElt (j x) h) = logCentered (x : E) := by
  refine specialize_field hs j (fun x => logCentered (x : E)) (fun x y hx hy =>
    logCentered_mul (by exact_mod_cast hx) (by exact_mod_cast hy)
      (mem_algebraicClosure_iff.mp x.property) (mem_algebraicClosure_iff.mp y.property)) ?_
  simpa using logCentered_rat (E := E) p

end OAI.NumberTheory.Transcendence.PadicLogarithms
