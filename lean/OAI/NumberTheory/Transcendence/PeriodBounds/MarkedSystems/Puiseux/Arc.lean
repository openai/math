module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Polynomial arcs on punctured lines

These Puiseux expansions describe the tangential fiber at a puncture.
-/

@[expose] public noncomputable section

open LaurentSeries Polynomial

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace Puiseux

variable {A B : Type} [CommRing A] [CommRing B] {r : ℝ}

/-- Summation yielding a prescribed family of points on a punctured disk. -/
def Tracks (x : punctured r → A →+* ℂ) (f : A →+* ℂ⸨X⸩) : Prop :=
  ∀ z a, HasSumAt (f a) z.val (x z a)

lemma Tracks.ready {x : punctured r → A →+* ℂ} {f} (h : Tracks x f) : Ready f r := by
  intro a z h0 hz
  have e := h ⟨z, h0, hz⟩ a
  rwa [show (f a).sumAt z = _ from e.sumAt]

lemma Tracks.reports {x : punctured r → A →+* ℂ} {s : Setting A} (h : Tracks x s.float)
    (hz : ‖q s.z‖ < r) : s.Reports (x ⟨_, q_ne _, hz⟩) :=
  ⟨h _, _, hz, h.ready⟩

lemma tracks_poly {x : punctured r → A[X] →+* ℂ} {f : A[X] →+* ℂ⸨X⸩}
    (hc : ∀ z a, HasSumAt (f (C a)) z.val (x z (C a)))
    (hx : ∀ z, HasSumAt (f X) z.val (x z X)) :
    Tracks x f := by
  intro z p
  induction p using Polynomial.induction_on with
  | C a => exact hc _ _
  | add p q ih jh => rw [map_add, map_add]; exact ih.add jh
  | monomial a n ih =>
    rw [pow_succ, ← mul_assoc, map_mul f, map_mul (x z)]
    exact ih.mul (hx _) z.property.1

lemma tracks_localization (S : Submonoid A) [Algebra A B] [IsLocalization S B]
    {x : punctured r → B →+* ℂ} {f : B →+* ℂ⸨X⸩}
    (h : Tracks (fun z => (x z).comp (algebraMap A B)) (f.comp (algebraMap A B))) :
    Tracks x f := by
  intro z b
  obtain ⟨⟨n,d⟩,e⟩ := IsLocalization.surj S b

  let i := algebraMap A B
  change b * i d = i n at e
  have u : IsUnit (i d) := IsLocalization.map_units _ d
  have hf : f b = f (i n) * (f (i d))⁻¹ := by
    rw [← e, map_mul, mul_assoc, mul_inv_cancel₀ (u.map f).ne_zero, mul_one]
  have hx : x z b = x z (i n) * (x z (i d))⁻¹ := by
    rw [← e, map_mul, mul_assoc, mul_inv_cancel₀ (u.map (x z)).ne_zero, mul_one]
  have hs (w : punctured r) : (f (i d)).sumAt w = x w (i d) :=
    (h w d).sumAt
  have hi := (h.ready d).inv (fun w hw =>
    (hs ⟨w,hw⟩).trans_ne (u.map (x ⟨w,hw⟩)).ne_zero)
  rw [hf, hx, ← hs]
  exact HasSumAt.mul (h z n) (hi z.property.1 z.property.2) z.property.1

end Puiseux

namespace PuncturedLineData

open scoped PowerSeries
open Puiseux

variable {A : Type} [CommRing A] (C : PuncturedLineData A)
variable (x : A →+* ℂ) (p : ℂ[X]) (z : ℂ)

/-- The arc does not lie identically in any puncture. -/
def ArcOK : Prop :=
  ∀ i ∈ C.holes, p ≠ Polynomial.C (x i)

open Classical in
/-- Setting over x with w-coordinate p (a polynomial arc).

Meant when ArcOK, i.e., the arc lies generically in the cage.
Fallback in the other case: use the auxiliary section.
-/
def arc : Setting C.B where
  float :=
    if h : C.ArcOK x p then C.ptHom (HahnSeries.C.comp x) (p : ℂ⟦X⟧) (by
      intro i hi
      apply isUnit_iff_ne_zero.mpr
      apply sub_ne_zero.mpr
      rw [RingHom.comp_apply, ← PowerSeries.coe_C, ← Polynomial.coe_C]
      exact HahnSeries.ofPowerSeries_injective.ne
        ((Polynomial.coe_injective ℂ).ne (h i hi)))
    else (HahnSeries.C.comp x).comp C.retraction
  z := z

@[simp] lemma arc_z : (C.arc x p z).z = z := rfl

lemma arc_base (a : A) :
    (C.arc x p z).float (algebraMap A C.B a) = HahnSeries.C (x a) := by
  simp only [arc]
  split
  · rw [ptHom_base, RingHom.comp_apply]
  · rw [RingHom.comp_apply, RingHom.comp_apply, retraction_base]

lemma arc_w (h : C.ArcOK x p) :
    (C.arc x p z).float C.w = (p : ℂ⟦X⟧) := by simp [arc, h]

variable {x p}

lemma conjugate_arc (σ : ℂ →+* ℂ) {x' : A →+* ℂ} {p' : ℂ[X]} (z z' : ℂ)
    (hx : ∀ a, σ (x a) = x' a) (hp : p.map σ = p') :
    Puiseux.Conjugate (C.arc x p z) (C.arc x' p' z') σ := by
  subst p'
  have eq : C.ArcOK x' (p.map σ) ↔ C.ArcOK x p := by
    simp only [ArcOK, ← hx, ← Polynomial.map_C σ, Ne,
      (Polynomial.map_injective σ σ.injective).eq_iff]
  suffices (mapHom σ).comp (C.arc x p z).float = (C.arc x' (p.map σ) z').float
    from DFunLike.congr_fun this
  apply C.hom_ext
  · intro a
    rw [RingHom.comp_apply, arc_base, mapHom_C, hx, arc_base]
  rw [RingHom.comp_apply]
  by_cases h : C.ArcOK x p
  · have he : PowerSeries.map σ p = ↑(p.map σ) := by
      ext
      rw [PowerSeries.coeff_map, coeff_coe, coeff_coe, coeff_map]
    rw [arc_w _ _ _ _ h, mapHom_coe, he, arc_w _ _ _ _ (eq.mpr h)]
  · simp only [arc, dite_eq_right (mt eq.mp h), dite_eq_right h, RingHom.comp_apply, mapHom_C, hx]

lemma ArcOK.of_ne (t : ℂ) (ht : ∀ i ∈ C.holes, p.eval t ≠ x i) : C.ArcOK x p := by
  intro i hi hh
  exact ht i hi (by rw [hh, eval_C])

lemma tracks_arc {r : ℝ} {u : punctured r → C.B →+* ℂ}
    (ok : C.ArcOK x p)
    (hb : ∀ t a, u t (algebraMap A C.B a) = x a)
    (hw : ∀ t, u t C.w = p.eval t.val) :
    Tracks u (C.arc x p z).float := by
  apply tracks_localization (Submonoid.powers C.divisor)
  apply tracks_poly
  · intro t a
    rw [RingHom.comp_apply, RingHom.comp_apply, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, hb, arc_base]
    exact HasSumAt.C _
  · intro t
    rw [RingHom.comp_apply, RingHom.comp_apply, ← w, hw, arc_w _ _ _ _ ok]
    exact HasSumAt.polynomial ..

variable {z}

/-- Reports criterion: the polynomial arc stays in the cage on a punctured
disk of strictly larger radius than required by the sector parameter. -/
lemma arc_reports {r : ℝ} (hz : ‖q z‖ < r)
    (hp : ∀ t : ℂ, t ≠ 0 → ‖t‖ < r → ∀ i ∈ C.holes, p.eval t ≠ x i)
    {v : C.B →+* ℂ} (hb : ∀ a, v (algebraMap A C.B a) = x a) (hw : v C.w = p.eval (q z)) :
    (C.arc x p z).Reports v := by
  let u (t : punctured r) := C.ptHom x (p.eval t) fun i hi =>
    isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hp _ t.prop.1 t.prop.2 i hi))
  have ok := ArcOK.of_ne C _ (hp _ (q_ne _) hz)
  have tracks : Tracks u (C.arc x p z).float :=
    C.tracks_arc z ok (fun _ _ => C.ptHom_base ..) (fun _ => C.ptHom_w ..)
  have e : v = u ⟨_, q_ne _, hz⟩ :=
    C.hom_ext (fun a => (hb a).trans (C.ptHom_base ..).symm)
      (hw.trans (C.ptHom_w ..).symm)
  rw [e]
  exact tracks.reports hz

end PuncturedLineData

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
