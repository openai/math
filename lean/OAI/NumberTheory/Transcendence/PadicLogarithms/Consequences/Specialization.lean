module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Universal specialization

Proof à la Consequences §1: use independent logs to describe the log ring.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex

variable {p : ℕ} [Fact p.Prime]

-- Use rational action via the algebra structure.
local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul

/-- Independence over any coefficient field consisting of algebraic numbers. -/
public lemma Independence.base (hi : Independence) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} {x : ι → ℂ_[p]} (hx : ∀ i, x i ∈ logs p)
    (hli : LinearIndependent ℚ x) :
    AlgebraicIndependent k x := by
  choose a hne halg ha using hx
  have : log ∘ a = x := funext ha
  subst x
  let i : k →+* cpAlg p :=
    (algebraMap k ℂ_[p]).codRestrict (cpAlg p) (fun y => mem_algebraicClosure_iff.mpr (hk y))
  let := i.toAlgebra
  have : IsScalarTower k (cpAlg p) ℂ_[p] :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (hi p _ a hne halg hli).restrictScalars i.injective

private lemma extend_additive {G E A : Type*} [AddCommGroup G] [AddCommGroup E]
    [AddCommGroup A] [DivisibleBy A ℤ] (g : G →+ E) (h : G →+ A)
    (hk : ∀ x, g x = 0 → h x = 0) :
    ∃ f : E →+ A, ∀ x, f (g x) = h x := by
  have hk' : g.rangeRestrict.ker ≤ h.ker := fun x hx =>
    hk x (congrArg Subtype.val (show g.rangeRestrict x = 0 from hx))
  let k := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨h, hk'⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    g.range.subtype Subtype.val_injective k
  refine ⟨f, fun x => (DFunLike.congr_fun hf (g.rangeRestrict x)).trans ?_⟩
  simp [k]

private abbrev divByInt (A : Type*) [AddCommGroup A] [Module ℚ A] : DivisibleBy A ℤ where
  div a n := (n : ℚ)⁻¹ • a
  div_zero := by simp
  div_cancel {n} a hn := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]

public theorem Specialization.assemblyStep : Independence → Specialization := by
  intro hi p hp k _ _ hk G _ A _ _ g h hker
  have := (algebraMap k ℂ_[p]).charZero
  let : Algebra ℚ A := RestrictScalars.algebra ℚ k A
  let := divByInt A
  obtain ⟨f, hf⟩ := extend_additive g h hker
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (logs p)
  let x : b → ℂ_[p] := Subtype.val
  have hind : AlgebraicIndependent k x :=
    Independence.base hi k hk (fun i => hb i.property) hli
  let R := Algebra.adjoin k (Set.range x)
  let φ : R →ₐ[k] A := (MvPolynomial.aeval (f ∘ x)).comp hind.aevalEquiv.symm.toAlgHom
  have hw (y : ℂ_[p]) (hy : y ∈ logs p) : ∃ z : R, R.val z = y ∧ φ z = f y := by
    have hy' : y ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hmem =>
      refine ⟨hind.aevalEquiv (MvPolynomial.X ⟨y, hmem⟩), ?_, ?_⟩
      · exact (hind.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X ..)
      · simp [φ, x]
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, ea, fa⟩ := ha
      obtain ⟨zb, eb, fb⟩ := hb
      exact ⟨za+zb, by rw [map_add, ea, eb], by rw [map_add, map_add, fa, fb]⟩
    | smul c y _ hy =>
      obtain ⟨z, ez, fz⟩ := hy
      exact ⟨c • z, by rw [map_rat_smul, ez], by rw [map_rat_smul, map_rat_smul, fz]⟩
  have hle : logRing p k ≤ R := by
    refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨z, rfl, _⟩ := hw y hy
    exact z.property
  refine ⟨φ.comp (Subalgebra.inclusion hle), fun y hy => ?_⟩
  obtain ⟨z, ez, fz⟩ := hw _ hy
  rw [AlgHom.comp_apply, ← hf, ← fz]
  exact congrArg φ (Subtype.ext ez.symm)

end OAI.NumberTheory.Transcendence.PadicLogarithms
