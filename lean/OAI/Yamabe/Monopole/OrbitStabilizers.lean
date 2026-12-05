module
public import OAI.Yamabe.Monopole.OrbitSets
public import OAI.Yamabe.Monopole.SpinorLift
public import OAI.Yamabe.Monopole.GaugeAdjointIdentities
import OAI.Yamabe.Monopole.LiftedGaugeAdjoint
import OAI.Yamabe.Monopole.OrbitWeights
import OAI.Yamabe.Monopole.MomentMapSharpBound

namespace OAI

/-! Disjointness and stabilizer facts. -/

public noncomputable section
namespace Yamabe.Monopole.Orbit

open CalibratedOrbit CoveringGaugeGroup
open Spinor hiding plus minus
open scoped RealInnerProductSpace

/-! ## Transporting orbit membership -/

private theorem move {i : CalibratedOrbit} {x : Spinor} (hx : x ∈ i.orbit) :
    ∃ g : CoveringGaugeGroup, gaugeLift g i.v = x := by
  simp only [gaugeLift_eq]
  exact hx

private theorem move_back {i : CalibratedOrbit} {x : Spinor} (hx : x ∈ i.orbit) :
    ∃ g : CoveringGaugeGroup, gaugeLift g x = i.v := by
  obtain ⟨g,rfl⟩ := move hx
  exact ⟨g⁻¹, by rw [map_inv]; exact (gaugeLift g).symm_apply_apply _⟩

private theorem transport {i j : CalibratedOrbit} {x : Spinor} (h : x ∈ i.orbit) (h' : x ∈ j.orbit) :
    ∃ g : CoveringGaugeGroup, gaugeLift g i.v = j.v := by
  obtain ⟨a,ha⟩ := move_back h'
  obtain ⟨b,rfl⟩ := move h
  exact ⟨a*b, by rw [map_mul]; exact ha⟩

/-! ## The regular orbit is infinitesimally free. -/

theorem reg_orbit_act_zero {x : Spinor} (hx : x ∈ regularOrbit.orbit)
    (T : GaugeAlgebra) (h : act T x = 0) : T = 0 := by
  obtain ⟨g,hg⟩ := move_back hx
  apply (ad g).injective
  rw [map_zero]
  apply reg_act_zero
  rw [← hg, act_eq, ← gaugeLift_herm, herm_def, h, smul_zero, map_zero, smul_zero]

private theorem disjoint_reg {i : CalibratedOrbit} (h : i ≠ regularOrbit) :
    Disjoint regularOrbit.orbit i.orbit := by
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨g,hg⟩ := transport hx hx'
  rw [gaugeLift_eq] at hg
  have ho : i.v ∈ regularOrbit.orbit := ⟨g,hg⟩
  apply stab_ne h
  apply reg_orbit_act_zero ho
  rw [act_eq, stab_v, smul_zero]

/-! ## A symmetry between representatives preserves the grade.

For the regular one this is automatic by infinitesimal freeness.
The singular grades are linear combinations of the moment and a central term,
which are preserved. -/

private theorem ad_moment (g : CoveringGaugeGroup) (x : Spinor) :
    moment (gaugeLift g x) 0 = ad g (moment x 0) := by
  apply ext_inner_right ℝ
  intro t
  obtain ⟨u,rfl⟩ := (ad g).surjective t
  rw [inner_ad, inner_moment_zero, inner_moment_zero, ← gaugeLift_herm, real_inner_gaugeLift]

private theorem fixes_singular {i j : CalibratedOrbit} (hi : i ≠ regularOrbit)
    {g : CoveringGaugeGroup}
    (h : gaugeLift g i.v = j.v) :
    ad g i.grade = i.grade := by
  have b := (ad_moment g i.v).symm
  rw [h, moment_v, moment_v] at b
  change ad g (GaugeAlgebra.basis (.inl (1,0))) = GaugeAlgebra.basis (.inl (1,0)) at b
  have d := ad_circle_vec g 1
  rw [GaugeAlgebra.circle_def, one_smul] at d
  cases i
  · exact False.elim (hi rfl)
  · rw [grade, map_sub, b, d]
  · rw [grade, map_add, b, d]

theorem ad_grade (i : CalibratedOrbit) (g : CoveringGaugeGroup) (h : gaugeLift g i.v = i.v) :
    ad g i.grade = i.grade := by
  by_cases hi : i = regularOrbit
  · subst i
    have e := (gaugeLift_herm g regularOrbit.grade regularOrbit.v).symm
    rw [h, grade_v, h] at e
    apply sub_eq_zero.mp
    apply reg_act_zero
    rw [act_eq, map_sub, _root_.sub_apply, e, grade_v, sub_self, smul_zero]
  · exact fixes_singular hi h

/-- Disjointness of singular orbits now follows since the plus grade
fails to grade the minus representative. -/
private theorem disjoint_singular : Disjoint plus.orbit minus.orbit := by
  refine Set.disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨g,hg⟩ := transport hx hx'
  have e := (gaugeLift_herm g plus.grade plus.v).symm
  rw [hg, grade_v, hg, fixes_singular (by decide) hg] at e
  exact wrong_grade e

theorem orbit_disjoint {i j : CalibratedOrbit} (h : i ≠ j) : Disjoint i.orbit j.orbit := by
  by_cases hi : i = regularOrbit
  · subst i; exact disjoint_reg h.symm
  by_cases hj : j = regularOrbit
  · subst j; exact (disjoint_reg h).symm
  cases i <;> cases j <;> try contradiction
  · exact disjoint_singular
  · exact disjoint_singular.symm

end Yamabe.Monopole.Orbit

end

end OAI
