module

public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.TangentExtension
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tensor norm over conjugates

A basis of Ω on a copy of K gives a nonzero alternating form `s`
on derivations (extend them and take the determinant of values on
the basis). Tensor norm down to the invariant field by multiplying
conjugate forms, and symmetrize by summing over the group so the
result takes values in the invariant field.

The output `exists_tensor` gives a nonzero multilinear map compatible
with all bounds from log charts, allowing a different chart on each
conjugate copy for local estimates. It takes as input any data of
fields and group action; applications to arithmetic limits follow later.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Module

variable {L E I : Type} [Field L] [CharZero L] [Field E] [CharZero E]
  [Algebra L E] [FiniteDimensional L E] [Fintype I] [DecidableEq I]

local notation "T" => Derivation ℚ L L

public section
open KaehlerDifferential

variable (E)

/-- Extend a derivation on L to E and use it to evaluate differentials. -/
def extend : T →ₗ[L] Dual E Ω[E⁄ℚ] :=
  (extendDual ℚ L E).comp (linearMapEquivDerivation ℚ L).symm.toLinearMap

lemma extend_D (d : T) (x : L) :
    extend E d (D ℚ E (algebraMap L E x)) = algebraMap L E (d x) := by
  refine (extendDual_D ℚ _ _ d.liftKaehlerDifferential x).trans ?_
  rw [Derivation.liftKaehlerDifferential_comp_D]

lemma extend_dlog (d : T) (x : L) :
    extend E d (dlog ℚ (algebraMap L E x)) = algebraMap L E (d x / x) := by
  rw [dlog, map_smul, smul_eq_mul, extend_D, div_eq_inv_mul, map_mul, map_inv₀]

variable {E}

/-- Determinant of log derivatives in E. -/
@[expose] def logdet (d : I → T) (x : I → E) : E :=
  (Matrix.of fun i j => extend E (d i) (dlog ℚ (x j))).det

lemma logdet_map (σ : E →ₐ[L] E) (d : I → T) (x : I → E) :
    σ (logdet d x) = logdet d (fun j => σ (x j)) := by
  rw [logdet, σ.map_det, logdet]
  apply congrArg Matrix.det
  ext i j
  exact (extendDual_natural σ (d i).liftKaehlerDifferential (x j)).symm

end

section Determinant

variable {K : Type} [Field K] [CharZero K]

private lemma dual_expand {J : Type} [Fintype J] (b : Basis J L E) (f : Dual E Ω[E⁄ℚ]) :
    ∃ d : J → T, (∑ j, b j • extend E (d j)) = f := by
  let u := KaehlerDifferential.map ℚ ℚ L E
  let g (j : J) : Dual L Ω[L⁄ℚ] :=
    (b.coord j).comp ((f.restrictScalars L).comp u)
  let D := KaehlerDifferential.linearMapEquivDerivation ℚ L (M := L)
  refine ⟨fun j => D (g j), dual_ext ℚ L E fun x => ?_⟩
  rw [LinearMap.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (b.sum_repr _)
  rw [LinearMap.smul_apply]
  change b j * (extendDual ℚ L E (D.symm (D (g j)))) _ = _
  rw [D.symm_apply_apply, extendDual_dlog]
  rw [Algebra.smul_def, mul_comm _ (b j)]
  rw [← map_dlog]
  rfl

private lemma detect (m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E)
    (f : I → Dual E Ω[E⁄ℚ]) (hf : m f ≠ 0) :
    ∃ d : I → T, m (fun i => extend E (d i)) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis L E
  choose d hd using fun i => dual_expand b (f i)
  apply hf
  rw [← funext hd, m.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [m.map_smul_univ, h (fun i => d i (r i)), smul_zero]

variable [Algebra K E]

omit [CharZero E] in
private lemma eval_det (b : Basis I K Ω[K⁄ℚ]) (P : I → Ω[K⁄ℚ] →ₗ[K] E)
    (x : I → Ω[K⁄ℚ]) :
    (Matrix.of fun i j => P i (b j)).det * algebraMap K E (b.det x) =
      (Matrix.of fun i j => P i (x j)).det := by
  rw [Basis.det_apply, (algebraMap K E).map_det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  conv_rhs => rw [← b.sum_repr (x j), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.of_apply, map_smul, Algebra.smul_def, mul_comm]
  rfl

end Determinant

variable {K : Type} [Field K] [CharZero K]

private lemma reference (θ : K →+* E) (b : Basis I K Ω[K⁄ℚ]) :
    ∃ s : MultilinearMap L (fun _ : I => T) E, (∃ d, s d ≠ 0) ∧
      ∀ d (x : I → K), s d * θ (b.det (fun j => dlog ℚ (x j))) =
        logdet d (fun j => θ (x j)) := by
  let := θ.toAlgebra
  let u := KaehlerDifferential.map ℚ ℚ K E
  let m : MultilinearMap E (fun _ : I => Dual E Ω[E⁄ℚ]) E :=
    Matrix.detRowAlternating.toMultilinearMap.compLinearMap (fun _ =>
      LinearMap.pi fun j => LinearMap.applyₗ (u (b j)))
  refine ⟨(m.restrictScalars L).compLinearMap (fun _ => extend E), ?_, ?_⟩
  · choose f hf using fun i =>
      exists_extend_dual E ((Algebra.linearMap K E).comp (b.coord i))
    refine detect m f ?_
    change (Matrix.of fun i j => f i (u (b j))).det ≠ 0
    have : Matrix.of (fun i j => f i (u (b j))) = 1 := by
      ext i j
      rw [Matrix.of_apply, hf, LinearMap.comp_apply, Algebra.linearMap_apply]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · intro d x
    let P i := ((extend E (d i)).restrictScalars K).comp u
    refine (eval_det b P (fun j => dlog ℚ (x j))).trans (congrArg Matrix.det ?_)
    ext i j
    exact congrArg (extend E (d i)) (map_dlog ..)

variable {G : Type} [Group G] [Fintype G] [MulSemiringAction G E]

section Trace

variable (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))

/-- The algebra endomorphism from a group element. -/
@[expose] public def conjugate (g : G) : E →ₐ[L] E where
  __ := MulSemiringAction.toRingHom G E g
  commutes' x := (fixed _).mpr ⟨x, rfl⟩ g

include fixed in
omit [CharZero L] [CharZero E] [FiniteDimensional L E] in
private lemma trace : ∃ t : E →ₗ[L] L, ∀ z, algebraMap L E (t z) = ∑ g : G, g • z := by
  let f : E →ₗ[L] E := ∑ g : G, (conjugate fixed g).toLinearMap
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L E)
    (LinearMap.ker_eq_bot.mpr (algebraMap L E).injective)
  refine ⟨p.comp f, fun z => ?_⟩
  have hf : f z = ∑ g : G, g • z := LinearMap.sum_apply _ _ _
  rw [LinearMap.comp_apply, ← hf]
  have hfix (g : G) : g • f z = f z := by
    rw [hf, Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => h • z)
  obtain ⟨x, hx⟩ := (fixed _).mp hfix
  rw [← hx]
  exact congrArg _ (DFunLike.congr_fun hp x)

include fixed in
omit [CharZero L] [FiniteDimensional L E] [Fintype I] [DecidableEq I] in
private lemma tensor_norm {P : Type} [AddCommGroup P] [Module L P]
    (s : MultilinearMap L (fun _ : I => P) E) (hs : ∃ d, s d ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => P) L, m ≠ 0 ∧
      ∀ d, algebraMap L E (m d) =
        ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
  obtain ⟨t, ht⟩ := trace fixed
  let m : MultilinearMap L (fun _ : Σ _ : G, I => P) L :=
    t.compMultilinearMap ((MultilinearMap.mkPiAlgebra L G E).compMultilinearMap
      fun g => (conjugate fixed g).toLinearMap.compMultilinearMap s)
  have hm d : algebraMap L E (m d) =
      ∑ h : G, ∏ g : G, (h * g) • s (fun i => d ⟨g, i⟩) := by
    change algebraMap L E (t (∏ g : G, g • s (fun i => d ⟨g, i⟩))) = _
    rw [ht]
    simp only [Finset.smul_prod', mul_smul]
  refine ⟨m, ?_, hm⟩
  intro h
  obtain ⟨d, hd⟩ := hs
  have eq (h : G) : (∏ g : G, (h * g) • s d) = ∏ g : G, g • s d :=
    Equiv.prod_comp (Equiv.mulLeft h) (fun g => g • s d)
  have hm' := hm (fun p => d p.2)
  simp only [h, zero_apply, map_zero, eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hm'
  refine mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Finset.prod_ne_zero_iff.mpr ?_) hm'.symm
  exact fun g _ => (map_ne_zero (conjugate fixed g)).mpr hd

end Trace

/-- Nonzero tensor on derivations over the invariant field.
For bounding its values locally, one chart suffices for each conjugate
of K, evaluated on derivations from a specified set `ball`. -/
public lemma exists_tensor
    (fixed : ∀ z : E, (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E))
    (θ : G → K →+* E)
    (heq : ∀ g h x, g • θ h x = θ (g * h) x)
    (b : Basis I K Ω[K⁄ℚ])
    {A : Type} (f : A → I → K) (J : A → K)
    (hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j))) (hne : ∀ a, J a ≠ 0) :
    ∃ m : MultilinearMap L (fun _ : Σ _ : G, I => T) L, m ≠ 0 ∧
      ∀ (w : AbsoluteValue E ℝ), IsNonarchimedean w →
        ∀ (ball : Set T) (C : G → ℝ),
        (∀ g, ∃ a, ∀ d : I → T, (∀ i, d i ∈ ball) →
          w (logdet d (fun j => θ g (f a j))) ≤ Real.exp (C g) * w (θ g (J a))) →
        ∀ d, (∀ p, d p ∈ ball) → w (algebraMap L E (m d)) ≤ Real.exp (∑ g, C g) := by
  obtain ⟨s, hs, hdet⟩ := reference (L := L) (θ 1) b
  obtain ⟨m, hm, hm'⟩ := tensor_norm fixed s hs
  refine ⟨m, hm, ?_⟩
  intro w hw ball C hc d hd
  have bound (g : G) (d : I → T) (hd : ∀ i, d i ∈ ball) :
      w (g • s d) ≤ Real.exp (C g) := by
    obtain ⟨a, ha⟩ := hc g
    have heq' x : conjugate fixed g (θ 1 x) = θ g x := by
      change g • θ 1 x = _
      rw [heq, mul_one]
    have hd' := congrArg (conjugate fixed g) (hdet d (f a))
    rw [← hJ, map_mul, logdet_map] at hd'
    simp only [heq'] at hd'
    apply le_of_mul_le_mul_right _ (w.pos ((map_ne_zero (θ g)).mpr (hne a)))
    rw [← map_mul]
    exact (congrArg w hd').le.trans (ha d hd)
  rw [hm']
  refine (hw.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun h _ => ?_)
  rw [map_prod, ← Equiv.sum_comp (Equiv.mulLeft h) C, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => w.nonneg _) fun _ _ =>
    bound _ _ (fun _ => hd _)

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
