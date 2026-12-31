module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Drift comparison and high-height test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

section

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {v v' : C} {w w' : D} {r d : ℝ}

lemma Drift.sends {f : C ⥤ D}
    (h : ∀ v, Drift P Q r d v (f.obj v)) : P.Sends Q f d where
  ge _ _ hv := (h _).lower hv
  low _ _ hv := (h _).upper hv

lemma Drift.iso (h : Drift P Q r d v w) (i : v ≅ v') (j : w ≅ w') :
    Drift P Q r d v' w' where
  lower hv _ lt :=
    Q.high_iso (h.lower (fun _ t => P.high_iso (hv t) i.symm) lt) j
  upper hv := Q.low_iso (h.upper (P.low_iso hv i.symm)) j
  mass := by rw [← P.mass_iso i, ← Q.mass_iso j]; exact h.mass
  charge := by
    rw [← P.mass_iso i, ← P.Z_iso i, ← Q.Z_iso j]
    exact h.charge

end

lemma Drift.show_iff
    {A B C D : DGCat.{0}} [Stable A] [Stable B] [Stable C] [Stable D]
    {P : Price A.triCat} {Q : Price B.triCat} {P' : Price C.triCat} {Q' : Price D.triCat}
    {f : A ⟶ C} {g : B ⟶ D} {s t d r r' : ℝ}
    (h : f.Shows P P' s) (k : g.Shows Q Q' t)
    (eq : r' * t = s * r)
    {v : A.Obj} {w : B.Obj} :
    Drift P' Q' r' d (f.obj v) (g.obj w) ↔ Drift P Q r d v w := by

  have he : (r' : ℂ) * t = (s : ℂ) * r := by exact_mod_cast eq
  have mass :
      r' * Q'.mass (g.obj w) ≤ (1 + d) * P'.mass (f.obj v) ↔
      r * Q.mass w ≤ (1 + d) * P.mass v := by
    rw [k.mass, h.mass, ← mul_assoc, eq, mul_assoc, mul_left_comm (1+d)]
    exact (mul_le_mul_iff_right₀ h.pos)
  have charge :
      ‖↑r' * Q'.Z (g.obj w) - P'.Z (f.obj v)‖ ≤ d * P'.mass (f.obj v) ↔
      ‖↑r * Q.Z w - P.Z v‖ ≤ d * P.mass v := by
    rw [k.charge, h.charge, h.mass, ← mul_assoc, he, mul_assoc,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
      mul_left_comm d]
    exact (mul_le_mul_iff_right₀ h.pos)
  constructor
  · intro H
    exact
      { lower := fun hv => k.ge_iff.mp (H.lower (h.ge_iff.mpr hv))
        upper := fun hv => k.low_iff.mp (H.upper (h.low_iff.mpr hv))
        mass := mass.mp H.mass
        charge := charge.mp H.charge }
  · intro H
    exact
      { lower := fun hv => k.ge_iff.mpr (H.lower (h.ge_iff.mp hv))
        upper := fun hv => k.low_iff.mpr (H.upper (h.low_iff.mp hv))
        mass := mass.mpr H.mass
        charge := charge.mpr H.charge }

variable {X Y X' Y' : Dial} {f : X.C.Obj → Y.C.Obj} {f' : X'.C.Obj → Y'.C.Obj}
    {φ : X.C ⟶ X'.C} {ψ : Y.C ⟶ Y'.C}
    {m : Meter} {a b r s : ℝ}


lemma Meter.Clutches.pull (hc : m.Clutches X' Y' f' a b r)
    (h : X.Shows X' φ s) (k : Y.Shows Y' ψ s)
    (sq : ∀ v, Nonempty (ψ.obj (f v) ≅ f' (φ.obj v))) :
    m.Clutches X Y f a b r := by
  intro z d sm v
  apply (Drift.show_iff (h z) (k z) (mul_comm r s)).mp
  exact (hc z d sm _).iso (Iso.refl _) (sq v).some.symm

lemma Meter.Clutches.dress {f' : X.C.Obj → Y'.C.Obj} (hc : m.Clutches X Y f a b r)
    (k : Y.Shows Y' ψ r) (sq : ∀ v, Nonempty (ψ.obj (f v) ≅ f' v)) :
    m.Clutches X Y' f' a b 1 := by
  intro z d sm v
  have hd := (Drift.show_iff (DMap.Shows.refl _) (k z) (Eq.refl (1*r))).mpr (hc z d sm v)
  exact hd.iso (DMap.objId _ _) (sq v).some


/-- At width of size at most `C*a`, request an error `1/u` by
taking height at least `K a u^g`. -/
lemma Meter.small_height (ok : m.OK) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {a b u : ℝ}, 0 < a → |b| ≤ C*a → 1 ≤ u →
      ∀ {z : ℍ}, K*a*u^m.g ≤ z.im → m.Small z a b (1/u) := by
  have hr : 0 < m.R := lt_of_lt_of_le zero_lt_one ok.2
  refine ⟨m.R * (1 + |C|), by positivity, ?_⟩
  intro a b u ha hb hu z hz
  have pu := lt_of_lt_of_le zero_lt_one hu
  refine ⟨by positivity, div_le_self (by norm_num) hu, ?_⟩
  rw [one_div, Real.inv_rpow pu.le, le_mul_inv_iff₀ (by positivity)]
  refine le_trans ?_ hz
  gcongr 1
  rw [mul_assoc, add_mul, one_mul]
  gcongr
  exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) ha.le)

/-- Small aperture and width suffice at fixed height floor. -/
lemma Meter.small_box (ok : m.OK)
    {δ y : ℝ} (h : 0 < δ) (l : δ ≤ 1) (py : 0 < y) :
    ∃ r : ℝ, 0 < r ∧
      ∀ {a b : ℝ}, a ≤ r → |b| ≤ r →
      ∀ {z : ℍ}, y ≤ z.im → m.Small z a b δ := by
  have hr : 0 < m.R := lt_of_lt_of_le zero_lt_one ok.2

  refine ⟨y*δ^m.g / (2*m.R), by positivity, ?_⟩
  intro a b ha hb z hz
  rw [le_div_iff₀ (by positivity)] at ha hb
  refine ⟨h, l, le_trans (b := y * δ ^ m.g) ?_ (by gcongr)⟩
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
