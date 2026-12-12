module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Hom
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange

/-!
Degree of a homomorphism. Over an arbitrary base we have the predicate
`HasDegree` (constant degree: degree zero means the zero map, and a given
positive degree means finite flat of that rank). The numerical `degree` is used on
connected nonempty bases, where it is well defined.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S : Type} [CommRing R] [CommRing S] {E F : EC R} {K : Type} [Field K] [IsAlgClosed K]

open Polynomial in
lemma exists_equation (E : EC K) (x : K) : ∃ y : K, E.toAffine.Equation x y := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero K
    (C 1 * X^2 + C (E.a₁ * x + E.a₃) * X + C (-(x^3 + E.a₂ * x^2 + E.a₄ * x + E.a₆)))
    (by rw [degree_quadratic one_ne_zero]; decide)
  rw [map_add,aeval_C,Algebra.algebraMap_self_apply] at hy
  exact ⟨y, by simpa [add_mul, ← add_assoc, WeierstrassCurve.Affine.equation_iff]
    using add_neg_eq_zero.mp hy⟩

instance (E : EC K) : Infinite E.Pt :=
  Infinite.of_injective (fun x => E.aff x _ (E.exists_equation x).choose_spec)
    fun _ _ e => ((E.aff_inj).mp e).1

lemma exists_ac (R : Type) [CommRing R] [Nontrivial R] :
    ∃ K : Type, ∃ _ : Field K, IsAlgClosed K ∧ Nonempty (R →+* K) := by
  let p : PrimeSpectrum R := Classical.ofNonempty
  let k := p.asIdeal.ResidueField
  exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
    ⟨(algebraMap k _).comp (algebraMap R k)⟩⟩

instance (E : EC R) [Nontrivial R] : Nonempty E.scheme.X := by
  obtain ⟨K,_,_,⟨i⟩⟩ := exists_ac R
  exact ⟨(E.lift i 0).support⟩

namespace Hom

lemma act_surjective (f : E.Hom F) [Surjective f.mor.hom] (i : R →+* K) :
    Function.Surjective (f.act i) := by
  intro Q
  obtain ⟨x,h⟩ := f.mor.ac_surjective ((F.points i).symm Q)
  exact ⟨E.points i x, by rw [act_points,h]; simp⟩


lemma ne_zero_of_surjective [Nontrivial R] (f : E.Hom F) [Surjective f.mor.hom] : f ≠ 0 := by
  obtain ⟨K,_,_,⟨i⟩⟩ := exists_ac R
  obtain ⟨Q,hQ⟩ := exists_ne (0 : (F.map i).Pt)
  obtain ⟨P,rfl⟩ := f.act_surjective i Q
  rintro rfl
  exact hQ (zero_act ..)

def HasDegree (f : E.Hom F) (d : ℕ) : Prop :=
  if d = 0 then f = 0
  else IsFinite f.mor.hom ∧ Flat f.mor.hom ∧ ∀ y, f.mor.hom.finrank y = d

/-- Degree; takes junk value when it varies across the base or the base is empty. -/
def degree (f : E.Hom F) : ℕ :=
  Classical.epsilon f.HasDegree

lemma hasDegree_zero {f : E.Hom F} : f.HasDegree 0 ↔ f = 0 := by
  simp [HasDegree]

lemma zero_hasDegree : (0 : E.Hom F).HasDegree 0 :=
  hasDegree_zero.mpr rfl

variable {f : E.Hom F} {d : ℕ}

lemma hasDegree_of_ne_zero (hd : d ≠ 0) : f.HasDegree d ↔
    IsFinite f.mor.hom ∧ Flat f.mor.hom ∧ ∀ y, f.mor.hom.finrank y = d := by
  rw [HasDegree,ite_eq_right hd]


lemma hasDegree_one {f : E.Hom F} : f.HasDegree 1 ↔ IsIso f.mor.hom := by
  rw [hasDegree_of_ne_zero one_ne_zero]
  constructor
  · rintro ⟨_,_,h⟩
    exact (Scheme.Hom.isIso_iff_finrank_eq _).mpr (funext h)
  · intro _
    exact ⟨inferInstance,inferInstance, fun _ => congrFun (Scheme.Hom.finrank_eq_one_of_isIso _) _⟩

lemma one_hasDegree : (1 : E.End).HasDegree 1 :=
  hasDegree_one.mpr (by rw [one_mor]; infer_instance)

namespace HasDegree

lemma finite (h : f.HasDegree d) (hd : d ≠ 0) : IsFinite f.mor.hom :=
  ((hasDegree_of_ne_zero hd).mp h).1

lemma flat (h : f.HasDegree d) (hd : d ≠ 0) : Flat f.mor.hom :=
  ((hasDegree_of_ne_zero hd).mp h).2.1

lemma finrank (h : f.HasDegree d) (hd : d ≠ 0) (y) : f.mor.hom.finrank y = d :=
  ((hasDegree_of_ne_zero hd).mp h).2.2 y

lemma surjective (h : f.HasDegree d) (hd : d ≠ 0) : Surjective f.mor.hom := by
  have := h.finite hd
  have := h.flat hd
  exact (Scheme.Hom.one_le_finrank_iff_surjective _).mp fun y =>
    (Nat.pos_of_ne_zero hd).trans_eq (h.finrank hd y).symm



lemma map (h : f.HasDegree d) (i : R →+* S) : (f.map i).HasDegree d := by
  obtain rfl|hd := eq_or_ne d 0
  · rw [hasDegree_zero.mp h,map_zero]
    exact zero_hasDegree
  obtain ⟨hfi,hfl,hr⟩ := (hasDegree_of_ne_zero hd).mp h
  exact (hasDegree_of_ne_zero hd).mpr
    ⟨MorphismProperty.of_isPullback (P := @IsFinite) (f.pullback i) hfi,
      MorphismProperty.of_isPullback (P := @Flat) (f.pullback i) hfl, fun y =>
        (Scheme.Hom.finrank_of_isPullback _ _ _ _ (f.pullback i) y).trans (hr _)⟩

lemma mapTo (h : f.HasDegree d) (i : R →+* S) {E' F'} (hE : E.map i = E') (hF : F.map i = F') :
    (f.mapTo i hE hF).HasDegree d := by
  subst E' F'
  exact h.map i

variable [Nontrivial R]

lemma ne_zero (h : f.HasDegree d) (hd : d ≠ 0) : f ≠ 0 := by
  have := h.surjective hd
  exact f.ne_zero_of_surjective

lemma eq_zero_iff (h : f.HasDegree d) : d = 0 ↔ f = 0 :=
  ⟨by rintro rfl; exact hasDegree_zero.mp h, not_imp_not.mp h.ne_zero⟩

lemma unique (h : f.HasDegree d) {d'} (h' : f.HasDegree d') : d = d' := by
  by_cases hf : f = 0
  · rw [h.eq_zero_iff.mpr hf,h'.eq_zero_iff.mpr hf]
  rw [← h.finrank (h.eq_zero_iff.not.mpr hf) (Classical.ofNonempty)]
  exact h'.finrank (h'.eq_zero_iff.not.mpr hf) _

lemma degree (h : f.HasDegree d) : f.degree = d :=
  unique (Classical.epsilon_spec ⟨d,h⟩) h

end HasDegree

variable [Nontrivial R]

@[simp] lemma degree_zero : degree (0 : E.Hom F) = 0 := zero_hasDegree.degree
@[simp] lemma degree_one : degree (1 : E.End) = 1 := one_hasDegree.degree

lemma degree_eq_one (f : E.Hom F) [IsIso f.mor.hom] : f.degree = 1 :=
  (hasDegree_one (f := f)).mpr inferInstance |>.degree

instance : Nontrivial E.End :=
  ⟨0,1,fun e => Nat.zero_ne_one (by rw [← degree_zero (E := E) (F := E), e, degree_one])⟩

end Hom

end OAI.NumberTheory.Transcendence.Modularity.EC
