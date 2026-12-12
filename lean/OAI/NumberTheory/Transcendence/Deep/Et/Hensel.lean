module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Lifting over henselian local rings

We work with Mathlib's `HenselianLocalRing`.
Via local presentations by standard étale algebras, we show smooth algebras
lift residue-field-valued points. In particular multivariate Hensel's lemma
(square system with unit Jacobian).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open IsLocalRing

/-- Strictly henselian local ring. -/
class StrictHenselian (R : Type*) [CommRing R] : Prop extends HenselianLocalRing R where
  sepClosed : IsSepClosed (ResidueField R)

attribute [instance] StrictHenselian.sepClosed

lemma isSepClosed_transfer {K L : Type*} [Field K] [Field L] [IsSepClosed L]
    (e : K ≃+* L) : IsSepClosed K := by
  refine IsSepClosed.of_exists_root K fun p _ hp hs => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero e.toRingHom p hp.degree_pos.ne' hs
  obtain ⟨y, rfl⟩ := (show Function.Surjective e.toRingHom from e.surjective) x
  rw [Polynomial.eval₂_at_apply, map_eq_zero] at hx
  exact ⟨y, hx⟩

instance (priority := 100) (K : Type*) [Field K] [IsSepClosed K] : StrictHenselian K where
  sepClosed := isSepClosed_transfer
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩).symm

namespace Hensel

open Polynomial

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

section

variable [Algebra A R]

private theorem stdEtale_pair_lift (P : StandardEtalePair A)
    (f : P.Ring →ₐ[A] ResidueField R) :
    ∃ g : P.Ring →ₐ[A] R, (IsScalarTower.toAlgHom A R (ResidueField R)).comp g = f := by
  have h := P.hasMap_X.map f
  obtain ⟨a, ha, ha'⟩ := ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mp (show HenselianLocalRing R from ‹_›)
    (P.f.map (algebraMap A R)) (P.monic_f.map _) (f P.X)
    (by rw [aeval_map_algebraMap]; exact h.1)
    (by rw [derivative_map, aeval_map_algebraMap]; exact h.isUnit_derivative_f.ne_zero)
  have ha'' : algebraMap R (ResidueField R) a = f P.X := ha'
  have hmap : P.HasMap a := by
    rw [Polynomial.IsRoot, eval_map_algebraMap] at ha
    refine ⟨ha, IsUnit.of_map (residue R) _ ?_⟩
    rw [← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply, ha'']
    exact h.2
  refine ⟨P.lift a hmap, P.hom_ext ?_⟩
  rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
  exact ha''

private theorem stdEtale_lift [Algebra.IsStandardEtale A S]
    (f : S →ₐ[A] ResidueField R) : ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation A S) := inferInstance
  obtain ⟨g, hg⟩ := stdEtale_pair_lift P.P (f.comp P.equivRing.symm.toAlgHom)
  refine ⟨g.comp P.equivRing.toAlgHom, fun s => ?_⟩
  simpa using DFunLike.congr_fun hg (P.equivRing s)

private theorem changeBase {B : Type*} [CommRing B] [Algebra A B] [Algebra B S]
    [IsScalarTower A B S] [Algebra.IsStandardEtale B S]
    (f : S →ₐ[A] ResidueField R) (g : B →ₐ[A] R)
    (hw : ∀ b, residue R (g b) = f (algebraMap B S b)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  let := g.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq fun a => (g.commutes a).symm
  let F : S →ₐ[B] ResidueField R :=
    { f with
      commutes' := by
        intro b
        rw [IsScalarTower.algebraMap_apply B R (ResidueField R)]
        exact (hw b).symm }
  obtain ⟨g', hg'⟩ := stdEtale_lift F
  exact ⟨g'.restrictScalars A, hg'⟩

private theorem mv_surjective {ι : Type*} (f : MvPolynomial ι A →ₐ[A] ResidueField R) :
    ∃ g : MvPolynomial ι A →ₐ[A] R, ∀ p, residue R (g p) = f p := by
  choose r hr using fun i => residue_surjective (f (MvPolynomial.X i))
  have h : (IsScalarTower.toAlgHom A R (ResidueField R)).comp (MvPolynomial.aeval r) = f := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hr i
  exact ⟨MvPolynomial.aeval r, DFunLike.congr_fun h⟩

/-- Smooth algebras lift points valued in the residue field of a henselian local ring. -/
theorem smooth_lift [Algebra.Smooth A S] (f : S →ₐ[A] ResidueField R) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := RingHom.ker_isPrime f.toRingHom
  obtain ⟨x, hx, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := RingHom.ker f.toRingHom)
  have hx : IsUnit (f x) := isUnit_iff_ne_zero.mpr hx
  let f' : Localization.Away x →ₐ[A] ResidueField R := IsLocalization.Away.liftAlgHom x hx
  obtain ⟨g, hg⟩ := mv_surjective
    (f'.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) _))
  obtain ⟨g', hg'⟩ := changeBase f' g hg
  refine ⟨g'.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg']
  simp [f']

end

variable {ι σ : Type*}

/-- Invert a presentation Jacobian to get a standard smooth algebra.
Compare Mathlib `RingTheory.Polynomial.UniversalFactorizationRing`
(Andrew Yang, étale instance there). -/
lemma standardSmooth_away_jacobian [Finite ι] [Finite σ]
    (P : Algebra.PreSubmersivePresentation A S ι σ) :
    Algebra.IsStandardSmooth A (Localization.Away P.jacobian) := by
  let Q := Algebra.PreSubmersivePresentation.localizationAway
    (Localization.Away P.jacobian) P.jacobian
  refine Algebra.SubmersivePresentation.isStandardSmooth
    ⟨Q.comp P, ?_⟩
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def, IsUnit.mul_iff]
  have : IsUnit (algebraMap S (Localization.Away P.jacobian) P.jacobian) :=
    IsLocalization.Away.algebraMap_isUnit _
  dsimp only [Q]
  rw [Algebra.PreSubmersivePresentation.localizationAway_jacobian]
  exact ⟨this, this⟩

lemma jacobian_lift [Finite ι] [Finite σ] [Algebra A R]
    (P : Algebra.PreSubmersivePresentation A S ι σ)
    (f : S →ₐ[A] ResidueField R) (h : IsUnit (f P.jacobian)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := standardSmooth_away_jacobian P
  obtain ⟨g, hg⟩ := smooth_lift
    (IsLocalization.Away.liftAlgHom (S := Localization.Away P.jacobian) _ h)
  refine ⟨g.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg]
  simp

/-- Multivariate Hensel lemma over a henselian local ring. -/
lemma exists_mv_root [Fintype ι] [DecidableEq ι]
    (P : ι → MvPolynomial ι R) (b : ι → R)
    (hb : ∀ i, (P i).eval b ∈ maximalIdeal R)
    (hj : IsUnit (Matrix.of fun i j => (MvPolynomial.pderiv j (P i)).eval b).det) :
    ∃ a : ι → R, (∀ i, (P i).eval a = 0) ∧ ∀ i, a i - b i ∈ maximalIdeal R := by
  let I := Ideal.span (Set.range P)
  let Q : Algebra.PreSubmersivePresentation R (MvPolynomial ι R ⧸ I) ι ι :=
    ⟨Algebra.Presentation.naive, id, Function.injective_id⟩
  let f₀ : MvPolynomial ι R →ₐ[R] ResidueField R :=
    (Algebra.ofId _ _).comp (MvPolynomial.aeval b)
  have hI : I ≤ RingHom.ker f₀ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change residue R (MvPolynomial.aeval b (P i)) = 0
    rw [MvPolynomial.aeval_eq_eval, residue_eq_zero_iff]
    exact hb i
  let f := Ideal.Quotient.liftₐ I f₀ (fun _ h => hI h)
  have hu : IsUnit (f Q.jacobian) := by
    rw [Q.jacobian_eq_jacobiMatrix_det]
    change IsUnit (residue R (MvPolynomial.aeval b Q.jacobiMatrix.det))
    apply IsUnit.map
    rw [MvPolynomial.aeval_eq_eval, RingHom.map_det, ← Matrix.det_transpose]
    convert hj using 3
    ext i j
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Q]
  obtain ⟨g, hg⟩ := jacobian_lift Q f hu
  let a := fun i => g (Q.val i)
  have he : MvPolynomial.aeval a = g.comp (MvPolynomial.aeval Q.val) := by
    ext; simp [a]
  refine ⟨a, fun i => ?_, fun i => ?_⟩
  · change MvPolynomial.eval a (Q.relation i) = 0
    rw [← MvPolynomial.aeval_eq_eval, he, AlgHom.comp_apply, Q.aeval_val_relation, map_zero]
  · dsimp only [a]
    rw [← residue_eq_zero_iff, map_sub, hg, sub_eq_zero]
    change residue R (MvPolynomial.aeval b (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X]

end Hensel

end OAI.NumberTheory.Transcendence
