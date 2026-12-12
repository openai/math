module

public import Mathlib.Analysis.Complex.Basic

/-!
# Intermediate vertices for H, §10

Use a dense set in either orientation. Compare PeriodRelations.Polytime.Approximation.
Density adapts code in Geo.SA.NashSimplex.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set Function

abbrev TiltedLaw := ℚ × ℚ

namespace TiltedLaw

def set {A : Type} [CommRing A] [Algebra ℚ A] (x : A) (p : TiltedLaw) : A :=
  algebraMap ℚ A p.1 + algebraMap ℚ A p.2 * x

lemma map {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) (x : A) (p : TiltedLaw) : f (set x p) = set (f x) p := by
  have h : f.comp (algebraMap ℚ A) = algebraMap ℚ B := Subsingleton.elim _ _
  simp only [set, map_add, map_mul, ← RingHom.comp_apply, h]

def wind : Set ℂ := {z | z ^ 2 = -1}

open Complex

lemma either {z : ℂ} (hz : z ∈ wind) : z = I ∨ z = -I :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (Eq.trans hz I_sq.symm)

lemma wind_finite : wind.Finite :=
  (finite_singleton (-I) |>.insert I).subset (fun _ hx => either hx)

lemma dense_I : DenseRange (set I) := by
  have h : set I = fun p => Complex.mk p.1 p.2 := by
    funext p; simp [set, Complex.ext_iff]
  rw [h]
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous

lemma dense_set {z : ℂ} (hz : z ∈ wind) : DenseRange (set z) := by
  rcases either hz with rfl | rfl
  · exact dense_I
  · refine dense_I.mono ?_
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact ⟨(a,-b), by simp [set]⟩

lemma set_injective {z : ℂ} (hz : z ∈ wind) : Injective (set z) := by
  intro p q h
  rcases either hz with rfl | rfl <;>
    simpa [set, Complex.ext_iff, Prod.ext_iff] using h

def clear (D : Set ℂ) : Set TiltedLaw := {p | ∀ z ∈ wind, set z p ∉ D}

lemma dense_clear {D : Set ℂ} (hD : D.Finite) {z : ℂ} (hz : z ∈ wind) :
    DenseRange (fun p : clear D => set z p) := by
  have hE := wind_finite.biUnion fun _ hw => hD.preimage (set_injective hw).injOn
  refine ((dense_set hz).sdiff_finite (hE.image (set z))).mono ?_
  rintro _ ⟨⟨p,rfl⟩,hpp⟩
  exact ⟨⟨p, fun _ hw hd => hpp ⟨p,mem_iUnion₂.mpr ⟨_,hw,hd⟩,rfl⟩⟩,rfl⟩

end TiltedLaw
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
