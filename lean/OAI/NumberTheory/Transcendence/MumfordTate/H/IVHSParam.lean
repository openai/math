module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# Parameter line for IVHS

We need only a family on a principal open subset of an affine line over ℂ.
This module bundles the parameter chart about zero, with its coordinate ring,
evaluation and analytic probe.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

open Filter Topology

structure Param where
  D : Polynomial ℂ
  nonvanishing : D.eval 0 ≠ 0

namespace Param

variable (P : Param)

def Good (z : ℂ) : Prop := P.D.eval z ≠ 0

lemma good_zero : P.Good 0 := P.nonvanishing

def line : Curves.Line ℂ := ⟨P.D, fun h => P.nonvanishing (by rw [h]; simp)⟩

abbrev R := P.line.R

abbrev t : P.R := P.line.t

instance : IsLocalization.Away P.D P.R :=
  inferInstanceAs (IsLocalization.Away P.line.d P.R)

lemma isOpen_good : IsOpen {z | P.Good z} :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr (fun z =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P.D z (Set.mem_univ z)).continuousAt)) continuous_const

lemma eventually_good : ∀ᶠ z in 𝓝 (0 : ℂ), P.Good z :=
  P.isOpen_good.mem_nhds P.good_zero

def evalSol (z : ℂ) (hz : P.Good z) : Sol (RingHom.id ℂ) P.R :=
  P.line.eval _ z (by rw [Polynomial.eval₂_id]; exact isUnit_iff_ne_zero.mpr hz)

def ev (z : ℂ) (hz : P.Good z) : P.R →+* ℂ :=
  (P.evalSol z hz).toRingHom

@[simp]
lemma ev_t (z : ℂ) (hz : P.Good z) : P.ev z hz P.t = z :=
  P.line.eval_t ..

@[simp]
lemma ev_poly (z : ℂ) (hz : P.Good z) (f : Polynomial ℂ) :
    P.ev z hz (algebraMap (Polynomial ℂ) P.R f) = f.eval z := by
  refine (P.line.sol_poly (P.evalSol z hz) f).trans ?_
  rw [Polynomial.eval₂_id]
  change f.eval (P.ev z hz P.t) = _
  rw [ev_t]

@[simp]
lemma ev_const (z : ℂ) (hz : P.Good z) (a : ℂ) :
    P.ev z hz (algebraMap ℂ P.R a) = a := by
  rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) P.R, ev_poly]
  simp

lemma ev_ext {A : Type*} [CommRing A] {f g : P.R →+* A}
    (hc : ∀ z : ℂ, f (algebraMap ℂ P.R z) = g (algebraMap ℂ P.R z))
    (ht : f P.t = g P.t) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers P.D)
  refine Polynomial.ringHom_ext (fun z => ?_) ht
  simpa only [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) P.R] using! hc z

def abs : Sp P.R ⟶ Sp ℂ := Sp.map (algebraMap ℂ P.R)

lemma ev_over (z : ℂ) (hz : P.Good z) :
    Sp.map (P.ev z hz) ≫ P.abs = 𝟙 (Sp ℂ) := by
  rw [abs, ← Sp.map_comp, ← Sp.map_id]
  exact congrArg Sp.map (RingHom.ext (P.ev_const z hz))

instance : Smooth P.abs := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  have : Algebra.Smooth (Polynomial ℂ) P.R :=
    Algebra.Smooth.of_isLocalization_Away P.D
  have : Algebra.Smooth ℂ (Polynomial ℂ) := {}
  exact RingHom.smooth_algebraMap.mpr (Algebra.Smooth.comp ℂ (Polynomial ℂ) P.R)

instance : IsSFT P.abs where

variable {P}

/-- A fiber as mapping to total space over ℂ. -/
def incl {z : ℂ} {hz : P.Good z} {Y : SchFT ℂ} {X : SchFT P.R}
    (c : SFT.Cart (Sp.map (P.ev z hz)) Y X) :
    Y ⟶ X.post P.abs :=
  ⟨c.hom, by rw [SFT.post_π, ← Category.assoc, c.over, Category.assoc, P.ev_over, Category.comp_id]⟩

variable (P)

/-! ### Analytic parameter -/

open scoped Classical in
/-- Convenience variant of `ev` to simplify writing analytic expressions. -/
def σ (z : ℂ) : P.R →+* ℂ :=
  if h : P.Good z then P.ev z h else P.ev 0 P.good_zero

lemma σ_of_good {z : ℂ} (hz : P.Good z) : P.σ z = P.ev z hz := dite_eq_left hz

lemma analyticAt_σ {z : ℂ} (hz : P.Good z) (r : P.R) :
    AnalyticAt ℂ (fun w => P.σ w r) z := by
  obtain ⟨n, p, h⟩ := IsLocalization.Away.surj P.D r
  have hp (q : Polynomial ℂ) : AnalyticAt ℂ (fun w => q.eval w) z :=
    AnalyticOnNhd.eval_polynomial q z (Set.mem_univ z)
  have h' (w : ℂ) (hw : P.Good w) := pow_ne_zero n hw
  refine ((hp p).div ((hp P.D).pow n) (h' z hz)).congr ?_
  filter_upwards [P.isOpen_good.mem_nhds hz] with w hw
  change _ / (P.D.eval w)^n = _
  rw [div_eq_iff (h' w hw), P.σ_of_good hw]
  simpa using congrArg (P.ev w hw) h.symm

/-- Probe any subset of parameter space; in practice a disk. -/
def probe (U : Set ℂ) (h : ∀ z ∈ U, P.Good z) :
    C(U, (Sp P.R).pt ℂ) where
  toFun z := Sp.pt (P.ev z (h z z.2))
  continuous_toFun := by
    refine Sp.continuous_pt fun r => ?_
    have e : Continuous (fun z : U => P.σ z r) :=
      continuous_iff_continuousAt.mpr fun z =>
        ((P.analyticAt_σ (h z z.2) r).continuousAt.comp continuous_subtype_val.continuousAt)
    exact e.congr (fun z => by rw [P.σ_of_good (h z z.2)])

lemma probe_apply (U : Set ℂ) (h : ∀ z ∈ U, P.Good z) (z : U) :
    P.probe U h z = Sp.pt (P.ev z (h z z.2)) := rfl

/-! ### The parameter at a point -/

/-- Equation for the fiber over `z`. -/
def delta (z : ℂ) := P.t - algebraMap ℂ P.R z

lemma poly_X_sub_C (z : ℂ) :
    algebraMap (Polynomial ℂ) P.R (Polynomial.X - Polynomial.C z) = P.delta z := by
  rw [delta, map_sub, IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) P.R]
  simp [t, Curves.Line.t]

lemma delta_ne_zero (z : ℂ) : P.delta z ≠ 0 := by
  rw [← poly_X_sub_C]
  exact fun e => Polynomial.X_sub_C_ne_zero z (P.line.injective (e.trans (map_zero _).symm))

lemma isUnit_delta {z : ℂ} (hz : ¬P.Good z) : IsUnit (P.delta z) := by
  have h : Polynomial.X - Polynomial.C z ∣ P.D :=
    Polynomial.dvd_iff_isRoot.mpr (not_not.mp hz)
  rw [← poly_X_sub_C]
  exact isUnit_of_dvd_unit (map_dvd _ h) P.line.d_unit

@[simp]
lemma ev_delta (z : ℂ) (hz : P.Good z) : P.ev z hz (P.delta z) = 0 := by
  simp [delta]

lemma delta_dvd_iff (z : ℂ) (hz : P.Good z) (a : P.R) :
    P.delta z ∣ a ↔ P.ev z hz a = 0 := by
  refine ⟨fun ⟨b, h⟩ => by rw [h, map_mul, ev_delta, zero_mul], fun ha => ?_⟩
  obtain ⟨n, f, hf⟩ := IsLocalization.Away.surj P.D a
  have h : Polynomial.X - Polynomial.C z ∣ f := Polynomial.dvd_iff_isRoot.mpr (by
    rw [Polynomial.IsRoot.def, ← P.ev_poly z hz, ← hf, map_mul, ha, zero_mul])
  have e := map_dvd (algebraMap (Polynomial ℂ) P.R) h
  rw [P.poly_X_sub_C, ← hf] at e
  exact (P.line.d_unit.pow n).dvd_mul_right.mp e

lemma ker_ev (z : ℂ) (hz : P.Good z) :
    RingHom.ker (P.ev z hz) = Ideal.span {P.delta z} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, delta_dvd_iff _ _ hz]

end Param

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
