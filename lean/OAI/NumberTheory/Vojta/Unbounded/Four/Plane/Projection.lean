module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Shear
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Generic projection as a simple extension

For any slope where degree after shearing is the plane degree, the
function field over the projection variable is precisely the extension
given by the shear equation. In particular, among tuples in field
extensions satisfying the equation with transcendental projection, the
condition that the ambient field has degree the plane degree over the
projection variable characterizes the function field.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open Polynomial
open scoped IntermediateField

variable {s : Curve} {a : K}

/-- Finite positive dimension comparison across an isomorphism of base fields. -/
private lemma finrank_iff {R S L M : Type} [Field R] [Field S] [Field L] [Field M]
    [Algebra R L] [Algebra S M] (e : R ≃+* S) (f : L →+* M)
    (h : ∀ r : R, f (algebraMap R L r) = algebraMap S M (e r))
    (hL : 0 < Module.finrank R L) :
    Module.finrank S M = Module.finrank R L ↔ Function.Bijective f := by
  let := Algebra.compHom M e.toRingHom
  have eq : Module.finrank R M = Module.finrank S M :=
    Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _) rfl
  rw [← eq]
  let g : L →ₐ[R] M := ⟨f, h⟩
  constructor
  · intro he
    have := FiniteDimensional.of_finrank_pos hL
    have := FiniteDimensional.of_finrank_pos (he.symm ▸ hL : 0 < Module.finrank R M)
    exact ⟨g.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.symm
      (f := g.toLinearMap)).mp g.injective⟩
  · intro hb
    exact (LinearEquiv.ofBijective g.toLinearMap hb).finrank_eq.symm

private def equation (s : Curve) (a : K) : (RatFunc K)[X] :=
  (shear a s.poly).map (algebraMap K[X] (RatFunc K))

private abbrev Root (s : Curve) (a : K) := AdjoinRoot (equation s a)

private def rootPair (s : Curve) (a : K) : Fin 2 → Root s a :=
  ![AdjoinRoot.root _, AdjoinRoot.of _ (algebraMap K[X] _ X) +
    algebraMap K _ a * AdjoinRoot.root _]

variable {F : Type} [Field F] [Algebra K F]

private lemma root_irr (hd : (shear a s.poly).natDegree = s.m) :
    Fact (Irreducible (equation s a)) := by
  have hi := s.valid.irr.map (shear a)
  have hp := hi.isPrimitive (hd.symm ▸ s.m_pos.ne')
  exact ⟨hp.irreducible_iff_irreducible_map_fraction_map.mp hi⟩

private lemma root_eval (hd : (shear a s.poly).natDegree = s.m)
    {r : Fin 2 → F} (ht : Transcendental K (proj a r)) (hr : MvPolynomial.aeval r s.poly = 0) :
    ∃ f : Root s a →ₐ[K] F, (∀ i, f (rootPair s a i) = r i) ∧
      (Module.finrank K⟮proj a r⟯ F = s.m ↔ Function.Bijective f) := by
  have := root_irr hd
  let e := RatFunc.algEquivOfTranscendental _ ht
  let φ := (K⟮proj a r⟯.val).comp e.toAlgHom
  have hφ (p) : φ (algebraMap K[X] _ p) = aeval (proj a r) p := by
    change K⟮proj a r⟯.val (RatFunc.algEquivOfTranscendental _ ht _) = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap,
      ← AlgHom.comp_apply, ← aeval_algHom]
    rfl
  have he : (equation s a).eval₂ φ (r 0) = 0 := by
    rw [equation, eval₂_map, show (φ : RatFunc K →+* F).comp (algebraMap K[X] _) =
      (aeval (proj a r)).toRingHom from RingHom.ext hφ]
    exact (eval_shear ..).trans hr
  let f := AdjoinRoot.liftAlgHom _ _ _ he
  have hz : f (AdjoinRoot.root _) = r 0 := AdjoinRoot.liftAlgHom_root ..
  have hf (p) : f (AdjoinRoot.of _ p) = φ p := AdjoinRoot.liftAlgHom_of ..
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hz
    · change f (AdjoinRoot.of _ _ + _) = _
      rw [map_add, hf, hφ, aeval_X, map_mul, hz, AlgHom.commutes]
      exact sub_add_cancel ..
  · have eq : Module.finrank (RatFunc K) (Root s a) = s.m :=
      finrank_quotient_span_eq_natDegree.trans ((natDegree_map_eq_of_injective
        (IsFractionRing.injective K[X] (RatFunc K)) _).trans hd)
    rw [← eq]
    exact finrank_iff e.toRingEquiv f.toRingHom hf (eq.symm ▸ s.m_pos)

public lemma transcendental_proj (hd : (shear a s.poly).natDegree = s.m) :
    Transcendental K (proj a s.χ) := by
  rintro ⟨p, hp, h⟩
  have ha : s.poly ∣ (shear a).symm (C p) := by
    rw [← s.aeval_ker, ← eval_shear a, AlgEquiv.apply_symm_apply, aevalTower_C]
    exact h
  have hdvd := map_dvd (shear a) ha
  rw [AlgEquiv.apply_symm_apply] at hdvd
  have hn := natDegree_le_of_dvd hdvd (C_ne_zero.mpr hp)
  rw [hd, natDegree_C] at hn
  exact s.m_pos.not_ge hn

private lemma root_tautological (hd : (shear a s.poly).natDegree = s.m) :
    Module.finrank K⟮proj a s.χ⟯ s.Fn = s.m ∧
    ∃ e : Root s a ≃ₐ[K] s.Fn, ∀ i, e (rootPair s a i) = s.χ i := by
  have := root_irr hd
  obtain ⟨f, hf, h⟩ := root_eval hd (transcendental_proj hd) s.aeval_poly
  have surj := AlgHom.fieldRange_eq_top.mp
    (s.eq_top f.fieldRange (fun i => AlgHom.mem_fieldRange.mpr ⟨_, hf i⟩))
  have hb : Function.Bijective f := ⟨f.injective, surj⟩
  exact ⟨h.mpr hb, AlgEquiv.ofBijective f hb, hf⟩

public lemma finrank_proj (hd : (shear a s.poly).natDegree = s.m) :
    Module.finrank K⟮proj a s.χ⟯ s.Fn = s.m :=
  (root_tautological hd).1

public lemma equiv_proj (hd : (shear a s.poly).natDegree = s.m)
    {r : Fin 2 → F} (ht : Transcendental K (proj a r)) (hr : MvPolynomial.aeval r s.poly = 0)
    (hf : Module.finrank K⟮proj a r⟯ F = s.m) :
    ∃ e : s.Fn ≃ₐ[K] F, e ∘ s.χ = r := by
  obtain ⟨e, he⟩ := (root_tautological hd).2
  obtain ⟨f, h, hf'⟩ := root_eval hd ht hr
  refine ⟨e.symm.trans (AlgEquiv.ofBijective f (hf'.mp hf)), ?_⟩
  funext i
  rw [Function.comp_apply, AlgEquiv.trans_apply, ← he, AlgEquiv.symm_apply_apply]
  exact h i

end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
