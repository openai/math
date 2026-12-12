module

public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveBounds
import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Rationality of the exceptional equation

We don't need semilinear invariance of the geometric criterion:
badness is characterized arithmetically by `Criterion`. A uniform
estimate on the conjugate curve would contradict unboundedness on
the original curve.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Criterion

open MvPolynomial

variable (σ : Gal(K/ℚ))

private lemma coords_conj (x : Fin 2 → K) : coords (σ ∘ x) = σ ∘ coords x := by
  funext i
  fin_cases i <;> simp [coords]

private lemma locus_conj {p : Poly} {x} (hx : x ∈ locus p) :
    σ ∘ x ∈ locus (map (σ : K →+* K) p) := by
  constructor
  · intro i
    rw [coords_conj]
    exact (map_ne_zero σ).mpr (hx.1 i)
  · exact (map_eval (σ : K →+* K) x p).symm.trans (by rw [hx.2, map_zero])

private lemma valid_conj (s : Curve) : PlaneCurve (map (σ : K →+* K) s.poly) where
  irr := s.valid.irr.map (mapEquiv _ σ.toRingEquiv)
  monic := by
    rw [MonomialOrder.leadingCoeff, coeff_map, MonomialOrder.degree,
      support_map_of_injective _ (σ : K →+* K).injective]
    change σ (MonomialOrder.lex.leadingCoeff s.poly) = 1
    rw [s.valid.monic, map_one]
  meets := s.valid.meets.elim fun _ hx => ⟨_, locus_conj σ hx⟩

variable {c : ℝ} (h : Criterion c) (hc : 0 ≤ c)
include h hc

private lemma maps_bad : Set.MapsTo (map (σ : K →+* K)) (bad c) (bad c) := by
  rintro _ ⟨s, hs, rfl⟩
  let t : Curve := ⟨_, valid_conj σ s⟩
  refine ⟨t, ?_, rfl⟩
  by_contra ht
  obtain ⟨C, e⟩ := h.good t ht 1 one_pos
  obtain ⟨E, hE, he⟩ := h.forced s hs
  let F := E.map σ.toAlgHom
  let j := E.equivMap σ.toAlgHom
  let : NumberField F := NumberField.of_ringEquiv E F j.toRingEquiv
  have hn : (locus s.poly \ locus 1).Nonempty := by simpa [locus] using s.valid.meets
  obtain ⟨x, ⟨hx, _⟩, hmem, hlt⟩ := he (C * cost 1 F) 1 hn
  have hy := locus_conj σ hx
  specialize e F _ hy.1 hy
  rw [coords_conj] at e
  have hm : ∀ i, (σ ∘ coords x) i ∈ F := fun i => ⟨_, hmem i, rfl⟩
  have hrad : rad F (σ ∘ coords x) ≤ rad E (coords x) := by
    rw [rad_eq hm, rad_eq hmem]
    exact radical_map_le j.toAlgHom.toRingHom (a := fun i => ⟨_, hmem i⟩)
      (fun i hi => hx.1 i (congrArg Subtype.val hi))
  have hh : hgt (σ ∘ coords x) = hgt (coords x) :=
    OAI.NumberTheory.Transcendence.Arith.projectiveHeight_map σ (coords x)
  exact hlt.not_ge (hh.ge.trans ((e hm).trans
    (add_le_add (mul_le_mul_of_nonneg_left hrad hc) le_rfl)))

-- Compare/adapted: Transcendence/Arith/Diophantine/Eliminate.exists_norm_poly.
private lemma fixes (hf : (bad c).Finite) :
    map (σ : K →+* K) (equation c) = equation c := by
  let f : Poly →+* Poly := map (σ : K →+* K)
  have hb : Set.BijOn f (bad c) (bad c) := by
    refine ⟨maps_bad σ h hc, (map_injective _ (σ : K →+* K).injective).injOn, ?_⟩
    intro p hp
    refine ⟨_, maps_bad σ.symm h hc hp, ?_⟩
    unfold f
    ext i
    rw [coeff_map, coeff_map]
    exact σ.apply_symm_apply _
  exact (f.toMonoidHom.map_finprod_mem id hf).trans
    (finprod_mem_eq_of_bijOn f hb (fun _ _ => rfl))

public lemma rational (hf : (bad c).Finite) :
    ∃ q : MvPolynomial (Fin 2) ℚ, map (algebraMap ℚ K) q = equation c := by
  refine mem_range_map_iff_coeffs_subset.mpr (fun x hx => ?_)
  obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hx
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => ?_
  exact (coeff_map (σ : K →+* K) _ _).symm.trans (by rw [fixes σ h hc hf])

end OAI.NumberTheory.Vojta.Unbounded.Four.Criterion
