module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.FunctionField
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Basic facts about plane curves and their affine coordinate rings
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial

lemma locus_subset_of_dvd {p q : Poly} (h : p ∣ q) : locus p ⊆ locus q := by
  rintro x ⟨hx, hp⟩
  exact ⟨hx, zero_dvd_iff.mp (hp ▸ map_dvd (eval x) h)⟩

lemma exists_curve {p : Poly} (hp : Irreducible p) (h : (locus p).Nonempty) :
    ∃ s : Curve, Associated p s.poly := by
  let c := MonomialOrder.lex.leadingCoeff p
  have hc : c ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hp.ne_zero
  have hu : IsUnit c⁻¹ := isUnit_iff_ne_zero.mpr <| inv_ne_zero hc
  have ha := associated_mul_unit_right p _ (hu.map C)
  refine ⟨⟨_, ha.irreducible hp, ?_, h.mono (locus_subset_of_dvd ha.dvd)⟩, ha⟩
  rw [MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C]
  exact mul_inv_cancel₀ hc

namespace Curve

lemma eq_of_associated {s t : Curve} (h : Associated s.poly t.poly) : s = t := by
  obtain ⟨u, hu⟩ := h
  rw [totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2] at hu
  have hc := congrArg MonomialOrder.lex.leadingCoeff hu
  rw [MonomialOrder.leadingCoeff_mul, s.valid.monic, t.valid.monic,
    MonomialOrder.leadingCoeff_C, one_mul] at hc
  rw [hc, map_one, mul_one] at hu
  exact Curve.ext hu

variable (s : Curve)

lemma m_pos : 0 < s.m := by
  apply Nat.pos_of_ne_zero
  intro he
  obtain ⟨x, -, hp⟩ := s.valid.meets
  have hc := totalDegree_eq_zero_iff_eq_C.mp he
  rw [hc, eval_C] at hp
  exact s.valid.irr.ne_zero (by rw [hc, hp, map_zero])

lemma aeval_apply (p : Poly) :
    aeval s.χ p = algebraMap s.CoordRing s.Fn (Ideal.Quotient.mk s.ideal p) := by
  have he : aeval s.χ =
      (IsScalarTower.toAlgHom K s.CoordRing s.Fn).comp (Ideal.Quotient.mkₐ K s.ideal) := by
    ext i
    rw [aeval_X]
    rfl
  rw [he]
  rfl

lemma aeval_ker (p : Poly) : aeval s.χ p = 0 ↔ s.poly ∣ p := by
  rw [s.aeval_apply, map_eq_zero_iff _ (IsFractionRing.injective ..),
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

lemma aeval_poly : aeval s.χ s.poly = 0 := (s.aeval_ker _).mpr dvd_rfl

lemma eq_top (A : IntermediateField K s.Fn) (h : ∀ i, s.χ i ∈ A) : A = ⊤ := by
  have mem (x : s.CoordRing) : algebraMap s.CoordRing s.Fn x ∈ A := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    let lift (i) : A := ⟨_, h i⟩
    have he : A.val (aeval lift p) = aeval s.χ p := comp_aeval_apply lift A.val p
    rw [← s.aeval_apply, ← he]
    exact Subtype.property _
  refine top_unique fun x _ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective s.CoordRing x
  exact A.div_mem (mem a) (mem b)

lemma f_generate : IntermediateField.adjoin K (Set.range s.f) = ⊤ := by
  apply s.eq_top
  intro i
  apply IntermediateField.subset_adjoin
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

end Curve

lemma map_coords {R S : Type} [CommRing R] [CommRing S]
    {F : Type} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (x : Fin 2 → R) (i : Fin 4) :
    φ (coords x i) = coords (φ ∘ x) i := by
  fin_cases i <;> simp [coords]

lemma Curve.f_ne_zero (s : Curve) (i : Fin 4) : s.f i ≠ 0 := by
  obtain ⟨x, hx, hp⟩ := s.valid.meets
  intro h
  have hdiv : s.poly ∣ coords X i := by
    rw [← s.aeval_ker, map_coords, show aeval s.χ ∘ X = s.χ from funext (aeval_X _)]
    exact h
  have hz := (locus_subset_of_dvd hdiv ⟨hx, hp⟩).2
  rw [map_coords, show eval x ∘ X = x from funext fun _ => eval_X ..] at hz
  exact hx i hz

end OAI.NumberTheory.Vojta.Unbounded.Four
