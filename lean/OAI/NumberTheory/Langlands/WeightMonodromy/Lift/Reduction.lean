module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Approx
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tube.Projection

/-!
# Residue and reduction

Tube points fix the residue field. We also record that an integer of
`C` can be represented in a finite model to any fixed precision; on
tube points this representation still works.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial Filter

variable {p : ℕ} [Fact p.Prime]

namespace Thick

variable {h : ℕ} {S : Type} [CommRing S]

lemma lift_aux (f : O p →+* S) (hs : (p : S) ^ h = 0) :
    Ideal.span {(p : O p) ^ h} ≤ RingHom.ker f := by
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast, hs]

/-- Descend a map. -/
def lift (f : O p →+* S) (hs : (p : S) ^ h = 0) : Thick p h →+* S :=
  Ideal.Quotient.lift _ f (lift_aux f hs)

lemma lift_red (f : O p →+* S) (hs : (p : S) ^ h = 0) (x : O p) :
    lift f hs (red _ x) = f x :=
  Ideal.Quotient.lift_mk _ _ _

lemma map_close (f : O p →+* S) (hs : (p : S) ^ h = 0) {x x' : O p}
    (hd : dist (x : Cp p) x' ≤ radius p h) : f x = f x' := by
  rw [← lift_red f hs x, ← lift_red f hs x', red_eq.mpr hd]

end Thick

open Thick

lemma Tube.Rep.close {y : Tube p} {x x' : O p} {v v' : Cp p} (hv : y.Rep x v)
    (hv' : y.Rep x' v') {h} (hle : h ≤ y.h)
    (hd : dist (x : Cp p) x' ≤ radius p h) : dist v v' ≤ radius p h := by
  have hs : (p : Thick p h) ^ y.h = 0 := pow_eq_zero_of_le hle Thick.pow_zero
  have e := map_close ((Thick.lift (red h) hs).comp y.act) Thick.pow_zero hd
  rw [RingHom.comp_apply, RingHom.comp_apply, hv.choose_spec, hv'.choose_spec, lift_red,
    lift_red] at e
  exact red_eq.mp e

lemma poly_rep [LocalInput p] (x : O p) (h : ℕ) :
    ∀ᶠ m : Model p in atTop, ∃ P : (base p)[X],
      dist (x : Cp p) (ev m.pi P) ≤ radius p h ∧
      ∀ y : Tube p, h ≤ y.h → ∀ b, y.Rep x b → ∀ v, y.Fits m v →
        dist b (ev v P) ≤ radius p h := by
  obtain ⟨a, ha, hd⟩ := exists_int_approx (O_norm_le x) h
  filter_upwards [eventually_covers ha] with m ⟨P, hP⟩
  subst a
  exact ⟨P, hd, fun _ hle _ hb _ hv => hb.close (hv.eval P) hle hd⟩

lemma ev_dist (P : (base p)[X]) {x z : Cp p} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    dist (ev x P) (ev z P) ≤ dist x z := by
  have hd : dist x z ≤ 1 := by
    apply chain (b := 0)
    · rwa [dist_zero_right]
    · rwa [dist_zero_left]
  induction P using Polynomial.induction_on with
  | C => rw [ev_C, ev_C, dist_self]; exact dist_nonneg
  | add _ _ h h' => rw [map_add, map_add]; exact chain_add h h'
  | monomial _ _ ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (ev z), ev_X, ev_X]
    exact (chain_mul (base_bounded.norm_ev _ hx) hx ih le_rfl hd).trans_eq (mul_one _)

lemma Tube.Rep.residue [LocalInput p] {y : Tube p} {x : O p} {b : Cp p}
    (hb : y.Rep x b) : dist b (x : Cp p) < 1 := by
  obtain ⟨m, P, hx, h⟩ := (poly_rep x 1).exists
  obtain ⟨v, hv⟩ := y.exists_fits m
  have hr : radius p 1 < 1 := (radius_one p).trans_lt (prime_inv_lt p)
  have hd : dist v m.pi < 1 := by
    refine (dist_triangle_max _ 0 _).trans_lt ?_
    rw [dist_zero_right, dist_zero_left, hv.norm, max_self]
    exact m.norm_lt
  apply (dist_triangle_max _ (ev v P) _).trans_lt
  refine max_lt ((h y y.deep.le b hb v hv).trans_lt hr) ?_
  apply (dist_triangle_max _ (ev m.pi P) _).trans_lt
  exact max_lt ((ev_dist _ hv.norm_le m.norm_lt.le).trans_lt hd)
    ((dist_comm ..).trans_lt (hx.trans_lt hr))

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
