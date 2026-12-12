module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Step
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Taylor infrastructure

Application of Curves Taylor lifting (works for arbitrary target rings).
Uniqueness and lifting frame laws.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems PowerSeries

variable {A G R S : Type} [CommRing A] [Group G] [CommRing R] [CommRing S]
variable (D : PuncturedLineData A) (F : Torsor D.B G)

theorem exists_isSlide (x : F →+* R) (δ : R) :
    ∃ s, IsSlide D F x δ s := by
  let b := x.comp (algebraMap D.B F)
  let a := b.comp (algebraMap A D.B)
  let z := C (b D.w) + C δ * X
  have hz : constantCoeff z = b D.w := by simp [z]
  have free (i : A) (hi : i ∈ D.holes) : IsUnit (z - (C.comp a) i) := by
    rw [isUnit_iff_constantCoeff, map_sub, hz]
    simpa [a] using (D.w_clear i hi).map b
  let p := D.ptHom _ z free
  have h : constantCoeff.comp p = b := by
    apply D.hom_ext
    · simp [p, a]
    · simp [p, hz]
  obtain ⟨s, hs, constant⟩ :=
    Curves.Taylor.exists_lift p x (fun r => DFunLike.congr_fun h r)
  refine ⟨s, constant, fun i => ?_, ?_⟩
  · simpa [p] using! hs (algebraMap A D.B i)
  · simpa [p] using! hs D.w

theorem isSlide_slide (x : F →+* R) (δ : R) :
    IsSlide D F x δ (slide D F x δ) := by
  rw [slide, dite_eq_left (exists_isSlide D F x δ)]
  exact (exists_isSlide D F x δ).choose_spec

variable {D F}

theorem IsSlide.unique {x : F →+* R} {δ : R} {s t}
    (hs : IsSlide D F x δ s) (ht : IsSlide D F x δ t) : s = t := by
  have he : s.comp (algebraMap D.B F) = t.comp (algebraMap D.B F) :=
    D.hom_ext (fun i => (hs.base i).trans (ht.base i).symm) (hs.w.trans ht.w.symm)
  exact Curves.Taylor.ext D.B (DFunLike.congr_fun he)
    fun i => (hs.center i).trans (ht.center i).symm

theorem IsSlide.eq_slide {x : F →+* R} {δ : R} {s}
    (hs : IsSlide D F x δ s) : s = slide D F x δ :=
  hs.unique (isSlide_slide ..)

variable (D F)

@[simp] theorem constant_slide (x : F →+* R) (δ : R) (i : F) :
    constantCoeff (slide D F x δ i) = x i := (isSlide_slide ..).center i

theorem slide_origin (x : F →+* R) (δ : R) (i : A) :
    slide D F x δ (origin D F i) = C (x (origin D F i)) :=
  (isSlide_slide ..).base i

theorem slide_coord (x : F →+* R) (δ : R) :
    slide D F x δ (coord D F) = C (x (coord D F)) + C δ * X :=
  (isSlide_slide ..).w

theorem slide_push (g : G) (x : F →+* R) (δ : R) :
    slide D F (F.push g x) δ = F.push g (slide D F x δ) := by
  symm
  apply IsSlide.eq_slide
  have o (i : A) : F.act (g⁻¹) (origin D F i) = origin D F i :=
    (F.act (g⁻¹)).commutes _
  have w : F.act (g⁻¹) (coord D F) = coord D F :=
    (F.act (g⁻¹)).commutes _
  constructor
  · simp
  · simp only [Torsor.push_apply, o, slide_origin, implies_true]
  · simp only [Torsor.push_apply, w, slide_coord]

theorem price_map {I : Type} (σ : qbar →+* R) (x : I → R) (φ : R →+* S)
    (v : List (qbar × I)) :
    φ (price σ x v) = price (φ.comp σ) (φ ∘ x) v := by simp [price, map_list_sum, Function.comp_def]

section
variable [Algebra ℚ A] {D F} {b : A →+* qbar} {v : Bool}
variable {σ : qbar →+* R} {x : F →+* R}

theorem LinesUp.slide (h : LinesUp D F b v σ x) (δ : R) :
    LinesUp D F b v (C.comp σ) (Jet.slide D F x δ) :=
  fun i hi => by rw [slide_origin, h i hi]; rfl

theorem LinesUp.push (h : LinesUp D F b v σ x) (g : G) :
    LinesUp D F b v σ (F.push g x) :=
  fun i hi => by rw [Torsor.push_apply, ← h i hi]; simp [origin]

theorem LinesUp.map (h : LinesUp D F b v σ x) (φ : R →+* S) :
    LinesUp D F b v (φ.comp σ) (φ.comp x) :=
  fun i hi => congrArg φ (h i hi)

variable [Fintype G] {f : Kit D F}

theorem Ready.sound_cut (hf : Ready D F f b v) (hx : LinesUp D F b v σ x) (δ : R) :
    f.Sound (cut D F σ x δ) :=
  (hf _ _ (hx.slide δ)).1

theorem Ready.deck_cut (hf : Ready D F f b v) (hx : LinesUp D F b v σ x)
    (g : G) (δ : R) :
    f.Deck g (cut D F σ x δ) (cut D F σ (F.push g x) δ) := by
  rw [cut, cut, slide_push]
  exact (hf _ _ (hx.slide δ)).2 g

end

/-- Each coefficient of a scaled Taylor series as the scaled price
of one fixed regular function. -/
@[expose] def ScaleCut : Prop := ∀ {A G R : Type} [CommRing A] [Group G] [CommRing R]
    (D : PuncturedLineData A) (F : Torsor D.B G)
    (σ : qbar →+* R) (x : F →+* R) (δ : R) (v : List (qbar × F)) (n : ℕ),
    coeff n (cut D F σ x δ v) =
      δ^n * price σ x (v.map fun (c,t) => (c, coeff n (slide D F (.id _) 1 t)))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
