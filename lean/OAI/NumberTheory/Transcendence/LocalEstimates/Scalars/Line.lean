module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import all OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.NumberTheory.Transcendence.Shared.FieldJet
import OAI.NumberTheory.Transcendence.Deep.RZ.Hensel
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian
import Mathlib.Analysis.Complex.Basic

/-!
# Line element

Reusable notions of velocities,
extracting from Rank.Least.
Consolidation in particular across field bases vs ℤ;
and of extension by prescribing values on
algebraically independent coordinates.
Also the derivative calculation.

Mechanism: tangent displacement v that kills all defining equations
is realized by a derivation of the entire field.
This is really an extension of jet-values on a tuple,
using characteristic zero (`extend`, via FieldJet).
Also works for arbitrarily prescribing
velocities on an algebraically independent tuple!
And Derivation applied to a polynomial
really has the tangent-velocity formula
by the *same* jet calculation (`dual_taylor`).
`chain`: allowing ℤ coefficients etc., d need only
kill their images.
`tangent` and `rat_tangent`: derivations over the base field,
resp. over ℚ (even testing just ℤ polynomials).

Adaptations from Rank.Least, Rank.Jacobian,
PeriodLemmas.RealTheory.Velocities, OAI.NumberTheory.Transcendence.PadicSchanuel.Rank,
OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact.Fill, Shared.FieldDerivation,
and the earlier local locus proofs. Extraction and prolongation use private imports.
Credit also Deep.RZ.Hensel and OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian,
Groups.Tangent.Field (including copying type);
Compare `df` in the earlier flow calculations
and OAI.NumberTheory.Transcendence.Exponential.Fields.BetaTaylor.
Includes drawing on the OAI-based code:
as credited in Shared.FieldDerivation, method from
OAI/LinearAlgebra/MatrixExponent/Rectangle/Verification/Geometry/Jacobian.lean
(openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68;
Apache 2.0).
-/

namespace OAI.NumberTheory.Transcendence.LocalEstimates.Ink.Line

open MvPolynomial TrivSqZeroExt
open scoped DualNumber

variable {ι : Type*}

public lemma df {R F : Type*} [CommSemiring R] [NontriviallyNormedField F]
    [Algebra R F] [Fintype ι] (P : MvPolynomial ι R) (x v : ι → F) :
    fderiv F (fun y => aeval y P) x v = ∑ i, aeval x (pderiv i P) * v i := by
  classical
  have e : ∑ i, v i • Pi.single i (1:F) = v := by
    ext
    simp [Finset.sum_apply, Pi.single_apply]
  nth_rw 1 [← e]
  simp [PolyImplicit.fderiv_aeval_single, mul_comm]

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  {R : Type*} [CommRing R] [Algebra R F]

public lemma chain [Fintype ι] (d : Derivation k F F) (x : ι → F) (P : MvPolynomial ι R)
    (h : ∀ a : R, d (algebraMap R F a) = 0) :
    ∑ i, aeval x (pderiv i P) * d (x i) = d (aeval x P) := by
  let f : F →+* F[ε] := FieldDerivation.prolong d
  have b : f.comp (algebraMap R F) = (algebraMap F _).comp (algebraMap R F) :=
    RingHom.ext fun a => TrivSqZeroExt.ext rfl (h a)
  have e := map_aeval x f P
  rw [b] at e
  exact congrArg snd (e.trans (Hensel.dual_taylor _ P x (d ∘ x))).symm

variable [CharZero F] {x v : ι → F}

private lemma extend (d : R →+* F[ε]) (hd : ∀ a, (d a).fst = algebraMap R F a)
    (hv : ∀ P : MvPolynomial ι R, aeval x P = 0 → eval₂Hom d (fun i => (x i, v i)) P = 0) :
    ∃ f : F →+* F[ε], (∀ a, (f a).fst = a) ∧
      (∀ a : R, f (algebraMap R F a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let j : ι → F[ε] := fun i => (x i, v i)
  obtain ⟨f,h,e⟩ := FieldJet.exists_section_of_subring (eval₂Hom d j).range (by
    rintro _ ⟨P,rfl⟩ hz
    let p := (fstHom F F F).toRingHom
    change p _ = 0 at hz
    rw [map_eval₂Hom, show p.comp d = algebraMap R F from RingHom.ext hd] at hz
    exact hv P hz)
  exact ⟨f, h, fun a => hd a ▸ e (d a) ⟨C a, eval₂Hom_C ..⟩,
    fun i => congrArg snd (e (j i) ⟨X i, eval₂Hom_X' ..⟩)⟩

-- Golf seam: Shared.FieldDerivation in terms of the same extension.
private lemma independent : type_of% (@FieldDerivation.lift_independent) := by
  intro K E _ _ _ _ I y hy v d hd
  exact extend d hd fun P h => by
    obtain rfl : P = 0 := hy (h.trans (map_zero _).symm)
    rw [map_zero]

variable [Fintype ι]

private lemma section_tangent
    (hv : ∀ P : MvPolynomial ι R, aeval x P = 0 → ∑ i, aeval x (pderiv i P) * v i = 0) :
    ∃ f : F →+* F[ε], (∀ a, (f a).fst = a) ∧ (∀ a : R, (f (algebraMap R F a)).snd = 0) ∧
      ∀ i, (f (x i)).snd = v i := by
  obtain ⟨f,h,hR,e⟩ := extend (x := x) (v := v)
    ((algebraMap F _).comp (algebraMap R F)) (fun _ => rfl) (by
      intro P hP
      rw [Hensel.dual_taylor]
      exact TrivSqZeroExt.ext hP (hv P hP))
  exact ⟨f,h,fun a => congrArg snd (hR a), e⟩

public lemma tangent
    (hv : ∀ P : MvPolynomial ι k, aeval x P = 0 → ∑ i, aeval x (pderiv i P) * v i = 0) :
    ∃ d : Derivation k F F, d ∘ x = v :=
  let ⟨f,h,z,e⟩ := section_tangent hv
  ⟨FieldDerivation.extract f h z, funext e⟩

public lemma rat_tangent
    (hv : ∀ P : MvPolynomial ι R, aeval x P = 0 → ∑ i, aeval x (pderiv i P) * v i = 0) :
    ∃ d : Derivation ℚ F F, d ∘ x = v := by
  obtain ⟨f,h,-,e⟩ := section_tangent hv
  have z : f.comp (algebraMap ℚ F) = (algebraMap F _).comp (algebraMap ℚ F) :=
    Subsingleton.elim ..
  exact ⟨FieldDerivation.extract f h (fun a => congrArg snd (RingHom.congr_fun z a)), funext e⟩

-- Golf seam for Groups.Tangent.Field's exists_section,
-- now that we also use FieldJet's stronger version.
private lemma early {A : Type} [CommRing A]
    (p : A →+* ℂ) (hi : Function.Injective p)
    (q : A →+* ℂ[ε]) (hq : ∀ a, (q a).fst = p a) :
    ∃ f : ℂ →+* ℂ[ε], (∀ a, (f a).fst = a) ∧ ∀ a, f (p a) = q a :=
  FieldJet.exists_section p hi q hq

end OAI.NumberTheory.Transcendence.LocalEstimates.Ink.Line
