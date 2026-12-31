module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Base
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Points of the arithmetic tube

A point of depth `h` is a ring homomorphism of `O_C` to `O_C/p^h`
that fixes unramified integers. Of course such maps factor through
`O_C/p^h`; real inertial elements supply the "crossings" (`cross`).

For convenience `h` is part of the data and varies over the
integers at least 2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial

variable {p : ℕ} [Fact p.Prime]

abbrev O (p : ℕ) [Fact p.Prime] := ↥(integers (Cp p))

lemma O_norm_le (x : O p) : ‖(x : Cp p)‖ ≤ 1 :=
  x.property

lemma pow_dvd {h : ℕ} {x : O p} : (p : O p) ^ h ∣ x ↔ ‖(x : Cp p)‖ ≤ radius p h := by
  let a := (p : O p) ^ h
  have e : ‖(a : Cp p)‖ = radius p h := by
    change ‖(integers (Cp p)).subtype ((p : O p) ^ h)‖ = _
    rw [map_pow, map_natCast, norm_pow_prime]
  constructor
  · rintro ⟨y, rfl⟩
    change ‖(a : Cp p) * y‖ ≤ _
    rw [norm_mul, ← e]
    exact mul_le_of_le_one_right (norm_nonneg _) (O_norm_le y)
  · intro hx
    have nz : 0 < ‖(a : Cp p)‖ := e.trans_gt (radius_pos ..)
    let y : O p := ⟨(x : Cp p) / a, by
      rw [mem_integers, norm_div, div_le_one nz, e]; exact hx⟩
    exact ⟨y, Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp nz)).symm⟩

/-- `O_C/p^h`. -/
def Thick (p : ℕ) [Fact p.Prime] (h : ℕ) : Type :=
  O p ⧸ Ideal.span {(p : O p) ^ h}

namespace Thick

variable {h : ℕ}

instance : CommRing (Thick p h) :=
  inferInstanceAs (CommRing (O p ⧸ _))

/-- Reduction modulo `p^h`. -/
def red (h : ℕ) : O p →+* Thick p h :=
  Ideal.Quotient.mk _

lemma red_surjective : Function.Surjective (red (p := p) h) :=
  Ideal.Quotient.mk_surjective

lemma red_eq {x y : O p} :
    red h x = red h y ↔ dist (x : Cp p) y ≤ radius p h := by
  rw [dist_eq_norm]
  exact Ideal.Quotient.eq.trans (Ideal.mem_span_singleton.trans pow_dvd)

lemma red_zero {x : O p} :
    red h x = 0 ↔ ‖(x : Cp p)‖ ≤ radius p h := by
  rw [← map_zero (red h), red_eq]
  exact by rw [← dist_zero_right]; rfl

lemma pow_zero : (p : Thick p h) ^ h = 0 := by
  rw [← map_natCast (red h), ← map_pow, red_zero, ← pow_dvd]

end Thick

open Thick

/-- Unramified constants as integers in `C`. -/
def ofBase : base p →+* O p :=
  (base p).subtype.codRestrict (integers (Cp p)) fun _ => base_bounded _

/-- Point of the arithmetic tube. -/
structure Tube (p : ℕ) [Fact p.Prime] where
  h : ℕ
  deep : 1 < h
  act : O p →+* Thick p h
  base_eq (a : base p) : act (ofBase a) = red h (ofBase a)

/-- Evaluate into the integers. -/
def oev (x : O p) : (base p)[X] →+* O p :=
  (ev (x : Cp p)).codRestrict (integers (Cp p))
    fun _ => base_bounded.norm_ev _ (O_norm_le x)

lemma coe_oev (x : O p) (P : (base p)[X]) :
    (oev x P : Cp p) = ev (x : Cp p) P :=
  rfl

@[simp] lemma oev_C (x : O p) (a : base p) :
    oev x (C a) = ofBase a :=
  Subtype.ext (ev_C ..)

@[simp] lemma oev_X (x : O p) : oev x X = x :=
  Subtype.ext (ev_X _)

lemma oev_comp (P Q : (base p)[X]) (x : O p) :
    oev x (P.comp Q) = oev (oev x Q) P :=
  Subtype.ext (ev_comp ..)

def Model.opi (m : Model p) : O p :=
  ⟨m.pi, m.norm_lt.le⟩

namespace Tube

variable {y : Tube p} {x : O p} {v : Cp p}

/-- `v` represents the image of `x`. -/
def Rep (y : Tube p) (x : O p) (v : Cp p) : Prop :=
  ∃ h : ‖v‖ ≤ 1, y.act x = red y.h ⟨v, h⟩

lemma Rep.norm_le (h : y.Rep x v) : ‖v‖ ≤ 1 :=
  h.choose

lemma rep_iff {v : O p} :
    y.Rep x (v : Cp p) ↔ y.act x = red y.h v :=
  ⟨fun h => h.choose_spec, fun h => ⟨v.property, h⟩⟩

lemma exists_rep (y : Tube p) (x : O p) : ∃ v, y.Rep x v := by
  obtain ⟨v, hv⟩ := red_surjective (y.act x)
  exact ⟨_, rep_iff.mpr hv.symm⟩

lemma Rep.dist_le {w : Cp p} (h : y.Rep x v) (h' : y.Rep x w) :
    dist v w ≤ radius p y.h :=
  red_eq.mp (h.choose_spec.symm.trans h'.choose_spec)

lemma rep_zero (y : Tube p) : y.Rep 0 0 :=
  @rep_iff _ _ y 0 0 |>.mpr (by rw [map_zero, map_zero])

lemma rep_base (y : Tube p) (a : base p) : y.Rep (ofBase a) a :=
  rep_iff.mpr (y.base_eq a)

lemma Rep.eval (P : (base p)[X]) (h : y.Rep x v) :
    y.Rep (oev x P) (ev v P) := by
  let b : O p := ⟨v, h.norm_le⟩
  have e : y.act.comp (oev x) = (red y.h).comp (oev b) := by
    ext a
    · simp only [RingHom.comp_apply, oev_C, y.base_eq]
    · simp only [RingHom.comp_apply, oev_X]
      exact h.choose_spec
  exact (rep_iff (v := oev b P)).mpr (DFunLike.congr_fun e P)

/-- `v` represents the point's coordinate in `m`. -/
abbrev Fits (y : Tube p) (m : Model p) (v : Cp p) :=
  y.Rep m.opi v

lemma exists_fits (y : Tube p) (m : Model p) : ∃ v, y.Fits m v :=
  y.exists_rep _

/-- Action on integers. -/
def onInts (g : Gp p) : O p →+* O p :=
  ((MulSemiringAction.toRingHom (Gp p) (Cp p) g).comp
    (integers (Cp p)).subtype).codRestrict (integers (Cp p)) fun x =>
      (norm_action g x).trans_le (O_norm_le x)

lemma onInts_base {g : Gp p} (hg : g ∈ inertia p) (a : base p) :
    onInts g (ofBase a) = ofBase a :=
  Subtype.ext (base_fixed a hg)

/-- Tube point from an inertial element. -/
def cross {h : ℕ} (hh : 1 < h) (g : inertia p) : Tube p where
  h := h
  deep := hh
  act := (red h).comp (onInts g)
  base_eq a := by rw [RingHom.comp_apply, onInts_base g.property]

lemma cross_rep {h : ℕ} (hh : 1 < h) (g : inertia p) (x : O p) :
    (cross hh g).Rep x ((g : Gp p) • (x : Cp p)) :=
  (rep_iff (v := onInts g x)).mpr rfl

lemma cross_fits {h : ℕ} (hh : 1 < h) (g : inertia p) (m : Model p) :
    (cross hh g).Fits m ((g : Gp p) • m.pi) :=
  cross_rep hh g _

end Tube

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
