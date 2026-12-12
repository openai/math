module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.FreeLifts
import OAI.NumberTheory.Vojta.Geometry.WittDifferential
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.GrowthBounds

/-!
## Change of coordinates and the Frobenius twists

We give the transition rule between the different chart lifts and calculate
its same-slot linear terms, the terms relevant for the symbol.

The latter calculation works as follows (in a single chart). Take the
linear coefficient for a slot-l variable. Below slot l it vanishes
by energy, so in additions and multiplications at slot l it is only
the differential term (see `WittDifferential`) that matters. Thus on the
field we get a derivation (valued in the ultraproduct, module action
with a Frobenius twist). We can identify it since we are in coordinates.

This is an elementary analogue of the transition and energy statements in
[L, Witt filtration lemma]; in particular, although we use ultraproducts,
the transition for a polynomial in the lifts (of any internal degree) requires
agreement only on a fixed finite number of inputs.
-/


noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
open Filter hiding mk
open MvPolynomial OAI.NumberTheory.ABC.Witt
open Ultrafield (mk mk_rep mk_eq_mk)
variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}
variable {J : Type} {s : ℕ} {E : ExtensionDatum U G}
variable {ι : k →+* WittUltraproduct U s U.k'} {c : Chart k G J}


section
variable [NeZero s]

private lemma coord_rep (F : Free E ι c) (j : J) :
    ∀ᶠ i in U.u, (F.lift (c.x j)).rep i =
      W.teich (C (E.red i (c.x j))) * wind E s j i := by
  rw [← ev_eq_mk, F.coord, bt, mk_mule]

omit [NeZero s] in
private lemma fixes_scalar {i : U.I} (m : Vel E J s i →ₐ[E.G' i] Vel E J s i)
    (w : W (U.p i) s (U.k' i)) :
    W.map m (W.map (algebraMap (U.k' i) _) w) = W.map (algebraMap (U.k' i) _) w := by
  ext j : 1
  exact m.commutes (algebraMap _ _ _)

end

/-! ## Transition maps -/

namespace Free
variable [NeZero s] {b : Chart k G J} (F : Free E ι b)

/-- Substitution, to express chart c in terms of chart b. -/
@[expose] public def sub (c : Chart k G J) (i : U.I) (v : Slots s × J) : Vel E J s i :=
  ((F.normalized (c.x v.2)).rep i).slot v.1

public theorem transition (F' : Free E ι c) (g : G) :
    ∀ᶠ i in U.u,
      W.map (aeval (R := E.G' i) (F.sub c i)) ((F'.lift g).rep i) = (F.lift g).rep i := by
  let m i : Vel E J s i →ₐ[E.G' i] Vel E J s i := aeval (F.sub c i)
  suffices (Ultrafield.map fun i => W.map (m i)).comp F'.lift = F.lift by
    rw [← Ultrafield.mk_eq_iff, map_rep]; exact RingHom.congr_fun this g
  apply frame_ext (frame_field c) drop drop_nil
  · intro z
    rw [RingHom.comp_apply, ← map_rep _ (F'.lift _), drop, Ultrafield.map_mk, ← map_rep, mk_eq_mk]
    filter_upwards [F'.base z, F.base z] with i h h'
    rw [W.base_map, h, h']
    exact (m i).commutes _
  · intro a
    rw [RingHom.comp_apply, ← map_rep, Ultrafield.mk_eq_iff]
    filter_upwards [F'.comm a, F.comm a] with i h h'
    rw [h, h', fixes_scalar]
  · intro j
    rw [RingHom.comp_apply, ← map_rep, Ultrafield.mk_eq_iff]
    have h : ∀ᶠ i in U.u, (F.lift (c.x j)).rep i =
        W.teich (C (E.red i (c.x j))) * (F.normalized (c.x j)).rep i := by
      rw [← ev_eq_mk, mk_mule, mk_rep]
      exact (F.bt_normalized _ (c.x_ne j)).symm
    filter_upwards [coord_rep F' j, F.base_normalized (c.x_ne j), h] with i hx hb he
    rw [hx, map_mul, W.map_teich, he, show m i (C _) = _ from (m i).commutes _]
    refine congrArg (_ * ·) ?_
    ext l : 1
    rw [W.slot_map, slot_wind]
    split
    · dsimp only [m]
      rw [aeval_X]
      rfl
    · have : l = 0 := Fin.ext (by change l.val = 0; omega)
      rw [map_one, this]
      exact hb.symm

end Free

/-! ## Calculation of same-slot linear coefficients -/

open WittDifferential

private def blind {σ R : Type} [CommRing R] (i : σ) : Subring (MvPolynomial σ R) where
  carrier := {f | AddMonoidAlgebra.coeff f (Finsupp.single i 1) = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change AddMonoidAlgebra.coeff (x + y) (Finsupp.single i 1) = 0
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy, zero_add]
  neg_mem' {x} hx := (coeff_neg ..).trans (by rw [hx, neg_zero])
  one_mem' := by classical exact (coeff_one _).trans (ite_eq_right (Ne.symm (by simp)))
  mul_mem' {x y} hx hy := by
    have c (f : MvPolynomial σ R) : constantCoeff (pderiv i f) =
        AddMonoidAlgebra.coeff f (Finsupp.single i 1) := by
      simp [constantCoeff_eq, coeff_pderiv]
    change AddMonoidAlgebra.coeff (x * y) _ = 0
    rw [← c, pderiv_mul, map_add, map_mul, map_mul, c, c, hx, hy, zero_mul, mul_zero, zero_add]

private lemma local_rule {p : ℕ} [Fact p.Prime] [NeZero s] {R : Type} [CommRing R] [CharP R p]
    {x y : W p s (MvPolynomial (Slots s × J) R)}
    (hx : WEnergy (Ewt p) x) (hy : WEnergy (Ewt p) y)
    {a b : R} (ha : W.base x = C a) (hb : W.base y = C b)
    (l : Slots s) (j : J) :
    let d := fun w => AddMonoidAlgebra.coeff (W.slot w l.val) (Finsupp.single (l, j) 1)
    d (x + y) = d x + d y ∧
      d (x * y) = a ^ p ^ l.val.val * d y + b ^ p ^ l.val.val * d x := by
  classical
  intro d
  let S := (W.map (p := p) (s := s) (blind (R := R) (l, j)).subtype).range
  -- The lower slots have zero such linear coefficient; hence so does
  -- the residual contribution in `symbol_cut`.
  have mem {w : W p s (MvPolynomial (Slots s × J) R)} (h : WEnergy (Ewt p) w) :
      cut l.val w ∈ S := by
    apply (witt_mem _ _).mpr
    intro i
    change (if _ then _ else _) ∈ _
    split
    · rename_i hi
      by_contra ne
      have bound := h i _ (mem_support_iff.mpr ne)
      simp only [Finsupp.weight_single, one_smul] at bound
      exact bound.not_gt (strictMono_energy p hi)
    · exact zero_mem _
  have kill {w} (h : w ∈ S) : d w = 0 := (witt_mem _ _).mp h l.val
  have main := symbol_cut (Int.castRingHom _) l.val l.property ![x, y]
  constructor
  · have he : (cut l.val x + cut l.val y).slot l.val =
        (x + y).slot l.val - (x.slot l.val + y.slot l.val) := by
      have e := main (X 0 + X 1)
      simpa [pderiv_X, Fin.sum_univ_two] using e
    have h := kill (S.add_mem (mem hx) (mem hy))
    refine sub_eq_zero.mp ?_
    simpa [d, he] using h
  · have he : (cut l.val x * cut l.val y).slot l.val = (x * y).slot l.val -
        (C (b ^ p ^ l.val.val) * x.slot l.val + C (a ^ p ^ l.val.val) * y.slot l.val) := by
      have e := main (X 0 * X 1)
      simpa [pderiv_X, Fin.sum_univ_two, ha, hb, iterateFrobenius_def] using e
    have h := kill (S.mul_mem (mem hx) (mem hy))
    refine sub_eq_zero.mp ?_
    rw [add_comm]
    simpa only [d, he, coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_C_mul] using h

open KaehlerDifferential

private lemma identify {R : Type} [CommRing R] (c : Chart k G J)
    (q : G →+* R) [DecidableEq J] (j : J) (d : G → R)
    (hr : ∀ x y, d (x+y) = d x + d y ∧ d (x*y) = q x * d y + q y * d x)
    (hk : ∀ x, d (algebraMap k G x) = 0)
    (hc : ∀ r, d (c.x r) = if r = j then q (c.x r) else 0) (g : G) :
    d g = q ((c.b.coord j) (D k G g)) := by
  let := q.toAlgebra
  let := (q.comp (algebraMap k G)).toAlgebra
  have : IsScalarTower k G R := .of_algebraMap_eq' rfl
  let δ : Derivation k G R := Derivation.mk' {
    toFun := d
    map_add' := fun x y => (hr x y).1
    map_smul' := fun x y => by rw [Algebra.smul_def, (hr _ _).2, hk, mul_zero, add_zero]; rfl
  } fun x y => (hr x y).2
  suffices δ.liftKaehlerDifferential = (Algebra.linearMap G R).comp (c.b.coord j) by
    simpa only [Derivation.liftKaehlerDifferential_comp_D] using! DFunLike.congr_fun this (D k G g)
  apply c.b.ext
  intro r
  change _ = q ((c.b.coord j) (c.b r))
  nth_rw 1 [c.hb]
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  change q _ * d _ = _
  rw [hc]
  by_cases h : r = j
  · rw [ite_eq_left h, ← map_mul, inv_mul_cancel₀ (c.x_ne r)]
    simp [h]
  · simp [h]

variable [NeZero s]

private lemma linear (F : Free E ι c) (l : Slots s) (j : J) (g : G) :
    ∀ᶠ i in U.u, AddMonoidAlgebra.coeff (((F.lift g).rep i).slot l.val) (Finsupp.single (l, j) 1) =
      E.red i (c.b.coord j (D k G g)) ^ U.p i ^ l.val.val := by
  classical
  let q := (Ultrafield.map fun i => iterateFrobenius (E.G' i) (U.p i) l.val.val).comp E.incl
  have rep (x : G) : q x = mk (fun i => E.red i x ^ U.p i ^ l.val.val) := (map_rep _ _).symm
  rw [← mk_eq_mk, ← rep]
  refine identify c q j (fun x => mk (fun i =>
    AddMonoidAlgebra.coeff (((F.lift x).rep i).slot l.val) (Finsupp.single (l, j) 1))) ?_ ?_ ?_ g
  · intro x y
    rw [rep x, rep y, ← mk_adde, ← mk_mule, ← mk_mule, ← mk_adde,
      mk_eq_mk, mk_eq_mk, ← eventually_and, map_add, map_mul]
    filter_upwards [F.energy_lift x, F.energy_lift y, F.base x, F.base y,
      ev_add (F.lift x) (F.lift y), ev_mul (F.lift x) (F.lift y)] with i hx hy ha hb e e'
    rw [e, e']
    exact local_rule hx hy ha hb l j
  · intro a
    rw [Ultrafield.mk_eq_zero]
    filter_upwards [F.comm a] with i h
    rw [h, W.slot_map, IsScalarTower.algebraMap_apply _ (E.G' i)]
    exact (coeff_C ..).trans (ite_eq_right (Ne.symm (by simp)))
  · intro r
    rw [rep]
    rw [← mk_zeroe, ← apply_ite mk, mk_eq_mk]
    filter_upwards [coord_rep F r] with i e
    rw [e, W.slot_teich_mul, slot_wind, dite_eq_left l.property, ← map_pow, coeff_C_mul]
    by_cases h : r = j <;> simp [coeff_single_X, h]

public theorem Free.sub_linear {b : Chart k G J} (F : Free E ι b) (c : Chart k G J)
    (l : Slots s) (r j : J) :
    ∀ᶠ i in U.u,
      AddMonoidAlgebra.coeff (F.sub c i (l, r)) (Finsupp.single (l, j) 1) =
      E.red i (b.b.repr (c.b r) j) ^ U.p i ^ l.val.val := by
  have e : b.b.repr (c.b r) j = (c.x r)⁻¹ * b.b.coord j (D k G (c.x r)) := by
    rw [c.hb, map_smul]
    rfl
  have h : ∀ᶠ i in U.u, E.red i (b.b.repr (c.b r) j) =
      E.red i ((c.x r)⁻¹) * E.red i (b.b.coord j (D k G (c.x r))) := by
    rw [← mk_eq_mk, mk_mule, E.mk_red, E.mk_red, E.mk_red, e, map_mul]
  filter_upwards [linear F l j (c.x r), F.rep_normalized (c.x r), h, red_inv E (c.x r)]
    with i hlin hrep hj hi
  simp only [Free.sub]
  rw [hrep, W.slot_teich_mul, ← map_pow, coeff_C_mul, hlin, hj, hi, mul_pow]

public theorem Free.sub_bound {b : Chart k G J} (F : Free E ι b) (c : Chart k G J)
    (v : Slots s × J) :
    ∀ᶠ i in U.u, Deg (Ewt (U.p i)) (Ewt (U.p i) v) (F.sub c i v) :=
  (F.energy_normalized (c.x v.2)).mono fun _ hi => hi v.1.val

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Jets
