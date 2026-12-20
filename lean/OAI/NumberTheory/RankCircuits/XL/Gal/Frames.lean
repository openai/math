module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Tilt
public import OAI.NumberTheory.RankCircuits.XL.Gal.Dye
public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Two
public import OAI.NumberTheory.RankCircuits.XL.North.Axis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open scoped Matrix
open Lode

variable {p : Nat.Primes}

namespace Frames

section

variable {A B : Type*} [CommRing A] [CommRing B]

def sign (A : Type*) [CommRing A] : Mat A := !![1,0;0,-1]

lemma map_sign (f : A →+* B) : f.mapMatrix (sign A) = sign B := by
  apply Matrix.ext
  intro i j
  change f (sign A i j) = _
  fin_cases i <;> fin_cases j <;> simp [sign]

lemma det_sign : (sign A).det = -1 := by simp [sign, Matrix.det_fin_two]

lemma sign_mul : sign A * sign A = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [sign, Matrix.mul_apply, Fin.sum_univ_two]

/-- Twisting average moves an involution to diag(1,-1). -/
def avg (x y : Mat A) : Mat A := y + sign A * y * x

lemma avg_mul {x : Mat A} (hx : x^2 = 1) (y : Mat A) :
    avg x y * x = sign A * avg x y := by
  rw [avg, add_mul, mul_assoc _ x x, ← pow_two, hx, mul_one,
    mul_add, ← mul_assoc, ← mul_assoc, sign_mul, one_mul, add_comm]

lemma avg_det_diff (x : Mat A) :
    (avg x 1).det - (avg x !![0,1;1,0]).det = 2 * (1 - x.det) := by
  simp only [avg, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [sign]
  ring

/-- Rescale upper right by the inverse of a. -/
def rescale (a : Aˣ) : (Mat A)ˣ where
  val := !![1,0;0,a.val]
  inv := !![1,0;0,(a⁻¹).val]
  val_inv := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma rescale_sign (a : Aˣ) : turn (rescale a) (sign A) = sign A := by
  rw [turn_eq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rescale, sign, Matrix.mul_apply, Fin.sum_univ_two]

lemma rescale_upper (a : Aˣ) (x : Mat A) :
    turn (rescale a) x 0 1 = x 0 1 * (a⁻¹).val := by
  simp only [turn_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp [rescale]

lemma rescale_lower (a : Aˣ) (x : Mat A) :
    turn (rescale a) x 1 0 = a.val * x 1 0 := by
  simp only [turn_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp [rescale]

lemma rescale_map_one (f : A →+* B) {a : Aˣ} (h : f a.val = 1) :
    turnMap f (rescale a) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change f ((rescale a).val i j) = (1 : Mat B) i j
  fin_cases i <;> fin_cases j <;> simp [rescale, h]

end

lemma two_ne (hp : 3 ≤ (p : ℕ)) : (2 : ZMod p) ≠ 0 := by
  have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  simpa using h

lemma invol_sign {K : Type*} [Field K] (ht : (2 : K) ≠ 0) {x : Mat K}
    (hx : x^2 = 1) (hd : x.det = -1) :
    ∃ u : (Mat K)ˣ, turn u x = sign K := by
  have : ∃ y, (avg x y).det ≠ 0 := by
    by_contra! h
    have e := avg_det_diff x
    rw [h, h, hd, sub_neg_eq_add, one_add_one_eq_two, sub_self] at e
    exact mul_ne_zero ht ht e.symm
  obtain ⟨y, hy⟩ := this
  exact ⟨(Two.unit hy).unit, (turn_eq ..).mpr (avg_mul hx y)⟩

section

variable {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ} {r : Resid χ}

lemma box (hr : r.Irred) (i j : Fin 2) : ∃ g, r.rho g i j ≠ 0 := by
  by_contra! h
  have all (m : Mat (ZMod p)) : m i j = 0 := by
    have hm : m ∈ Submodule.span (ZMod p) (Set.range r.rho) := hr.ge (Submodule.mem_top)
    induction hm using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨g, rfl⟩; exact h g
    | zero => rfl
    | add x y _ _ hx hy => rw [Matrix.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [Matrix.smul_apply, hx, smul_zero]
  exact one_ne_zero ((Matrix.single_apply_same ..).symm.trans (all (Matrix.single i j 1)))

lemma both (hr : r.Irred) : ∃ g, r.rho g 0 1 ≠ 0 ∧ r.rho g 1 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := box hr 0 1
  obtain ⟨h, hh⟩ := box hr 1 0
  by_cases eg : r.rho g 1 0 ≠ 0
  · exact ⟨g, hg, eg⟩
  by_cases eh : r.rho h 0 1 ≠ 0
  · exact ⟨h, eh, hh⟩
  push Not at eg eh
  have last (u : G) (e : r.rho u 0 1 * r.rho u 1 0 = 0) : r.rho u 1 1 ≠ 0 := by
    intro hz
    apply Matrix.det_ne_zero_of_left_inverse (A := r.rho u) (B := r.rho u⁻¹) ?_
    · rw [Matrix.det_fin_two, e, hz, mul_zero, sub_self]
    · rw [← map_mul, inv_mul_cancel, map_one]
  refine ⟨g*h, ?_, ?_⟩
  · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, eh, mul_zero, zero_add]
    exact mul_ne_zero hg (last h (by rw [eh, zero_mul]))
  · rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, eg, zero_mul, zero_add]
    exact mul_ne_zero (last g (by rw [eg, mul_zero])) hh

end

lemma normalize (hp : 3 ≤ (p : ℕ)) (r : GRes p) (hr : r.Irred) :
    ∃ (a : Anchor p) (u : (Mat (ZMod p))ˣ), r.tilt u = a.bar := by
  obtain ⟨v, hv⟩ := invol_sign (two_ne hp) (x := r.rho conjInf)
    (by rw [← map_pow, conjInf_sq, map_one]) (by rw [r.det_rho, cycl₁_conjInf]; rfl)
  obtain ⟨g, hg, hk⟩ := both ((r.tilt_irred v).mpr hr)
  let b := Units.mk0 _ hg
  refine ⟨⟨r.tilt (rescale b * v), hp, (r.tilt_irred _).mpr hr, g, ?_, ?_, ?_⟩, _, rfl⟩
  · rw [Resid.tilt_rho, turn_mul, hv, rescale_sign]
    rfl
  · rw [Resid.tilt_rho, turn_mul, rescale_upper]
    exact Units.mul_inv b
  · rw [Resid.tilt_rho, turn_mul, rescale_lower]
    exact mul_ne_zero hg hk

lemma invol_lift (hp : 3 ≤ (p : ℕ)) {x : Mat ℤ_[p]} (hx : x^2 = 1)
    {u : (Mat (ZMod p))ˣ} (e : turn u (PadicInt.toZMod.mapMatrix x) = sign (ZMod p)) :
    ∃ v : (Mat ℤ_[p])ˣ, baseRed p v = u ∧ turn v x = sign ℤ_[p] := by
  let y := matLift ((2 : ZMod p)⁻¹ • u.val)
  have red : PadicInt.toZMod.mapMatrix (avg x y) = u.val := by
    rw [turn_eq] at e
    rw [avg, map_add, map_mul, map_mul, map_sign, matLift_red,
      mul_assoc, smul_mul_assoc, e, mul_smul_comm, ← mul_assoc, sign_mul, one_mul,
      ← add_smul, ← two_mul, mul_inv_cancel₀ (two_ne hp), one_smul]
  have h : IsUnit (avg x y) := by rw [mat_unit, red]; exact u.isUnit
  exact ⟨h.unit, Units.ext red, (turn_eq ..).mpr (avg_mul hx y)⟩

lemma normalize_lift {a : Anchor p} (V : GRep p) {u : (Mat (ZMod p))ˣ}
    (h : V.bar.tilt u = a.bar) :
    ∃ v : (Mat ℤ_[p])ˣ, baseRed p v = u ∧
      (V.tilt v).rho conjInf = sign ℤ_[p] ∧ (V.tilt v).rho a.h 0 1 = 1 := by
  have e : (V.bar.tilt u).rho conjInf = sign (ZMod p) := by rw [h]; exact a.sigma
  obtain ⟨w, hw, hs⟩ := invol_lift a.three_le (x := V.rho conjInf) (u := u)
    (by rw [← map_pow, conjInf_sq, map_one]) e
  have red : PadicInt.toZMod ((V.tilt w).rho a.h 0 1) = 1 := by
    rw [← GRep.bar_rho_apply, GRep.tilt_bar, hw, h, a.upper]
  let b := (padic_unit_iff.mpr (red.trans_ne one_ne_zero)).unit
  have hb : baseRed p (rescale b) = 1 := rescale_map_one _ red
  refine ⟨rescale b * w, by rw [map_mul, hb, one_mul, hw], ?_, ?_⟩
  · rw [V.tilt_rho, turn_mul, hs, rescale_sign]
  · rw [V.tilt_rho, turn_mul, rescale_upper]
    exact Units.mul_inv b

end Frames

variable {r : GRes p} {a : Anchor p} {V : GRep p} {z : Packet a}

/-- A packet with integral coefficients, matching trace and local properties. -/
structure Packet.Fits (z : Packet a) (V : GRep p) : Prop where
  solid : z.Solid
  tr (g) : z.tr g = ink p (V.tr g)
  ur (q) : z.Ur q ↔ V.Ur q
  tame (q) : z.Tame q ↔ V.Tame q
  finiteAt (q) : z.FiniteAt q ↔ V.FiniteAt q
  hasInv (q) : z.HasInv q ↔ V.HasInv q

lemma Packet.Fits.trFr (h : z.Fits V) (q) : z.trFr q = ink p (V.trFr q) := h.tr _

/-- A normalized residual frame, matching trace and local properties, allowing
normalization of any integral lift. -/
structure Anchor.Fits (a : Anchor p) (r : GRes p) : Prop where
  tr (g) : a.bar.tr g = r.tr g
  adequate : a.bar.Adequate ↔ r.Adequate
  mild : a.bar.Mild ↔ r.Mild
  ur (q) : a.bar.Ur q ↔ r.Ur q
  tame (q) : a.bar.Tame q ↔ r.Tame q
  scalarI (q) : a.bar.ScalarI q ↔ r.ScalarI q
  scalarW (q) : a.bar.ScalarW q ↔ r.ScalarW q
  packet (V : GRep p) : V.bar = r → ∃ z : Packet a, z.Fits V

lemma Anchor.Fits.trFr (h : a.Fits r) (q) : a.bar.trFr q = r.trFr q := h.tr _

theorem Anchor.fits_of_tilt {u : (Mat (ZMod p))ˣ} (h : r.tilt u = a.bar) : a.Fits r where
  tr g := by rw [← h]; exact r.tilt_tr u g
  adequate := by rw [← h]; exact r.tilt_adequate u
  mild := by rw [← h]; exact r.tilt_mild u
  ur q := by rw [← h]; exact (r.here q).tilt_ur u
  tame q := by rw [← h]; exact (r.here q).tilt_tame u
  scalarI q := by rw [← h]; exact (r.here q).tilt_scalarI u
  scalarW q := by rw [← h]; exact (r.here q).tilt_scalarW u
  packet V e := by
    subst r
    obtain ⟨v, hv, hs, hu⟩ := Frames.normalize_lift V h
    let W := V.tilt v
    have hb : W.bar = a.bar := (V.tilt_bar v).trans (by rw [hv, h])
    have hs' : (W.dye hb).rho conjInf = Frames.sign (QL p) := by
      rw [W.dye_rho, hs, Frames.map_sign]
    have hu' : (W.dye hb).rho a.h 0 1 = 1 := by
      change ink p ((V.tilt v).rho a.h 0 1) = 1
      rw [hu, map_one]
    refine ⟨⟨W.dye hb, hs', hu'⟩, W.dye_solid hb, fun g => ?_, ?_, ?_, ?_, ?_⟩
    · exact (W.dye_tr hb g).trans (congrArg _ (V.tilt_tr v g))
    · exact fun q => (W.dye_ur hb q).trans (V.tilt_ur v q)
    · exact fun q => (W.dye_tame hb q).trans (V.tilt_tame v q)
    · exact fun q => (W.dye_finiteAt hb q).trans (V.tilt_finiteAt v q)
    · exact fun q => (W.dye_hasInv hb q).trans (V.tilt_hasInv v q)

/-- Normalize an irreducible residual representation, with simultaneous
normalization of any integral lifts. -/
theorem GRes.exists_anchor (r : GRes p) (hp : 3 ≤ (p : ℕ)) (hr : r.Irred) :
    ∃ a : Anchor p, a.Fits r := by
  obtain ⟨a, u, h⟩ := Frames.normalize hp r hr
  exact ⟨a, Anchor.fits_of_tilt h⟩

end OAI.NumberTheory.RankCircuits.XL.Gal
