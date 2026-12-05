module
public import OAI.Yamabe.Monopole.SpinorLift
public import OAI.Yamabe.Monopole.GaugeGroup

namespace OAI

/-! # The effective gauge action on Spinor -/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open Manifolds
open scoped Quaternion ComplexConjugate

private theorem trivial_iff (g : CoveringGaugeGroup) : gaugeLift g = 1 ↔ gaugeMatrix g = 1 := by
  constructor
  · intro h
    apply operator_injective
    rw [operator_one]
    ext v : 1
    rw [← gaugeLift0_def, ← gaugeLift_eq, h]
    rfl
  · intro h
    ext v : 2
    rw [gaugeLift_eq, gaugeLift0_def, h, operator_one]
    rfl

theorem gaugeLift_k1 : gaugeLift GaugeGroup.k1 = 1 := by
  rw [trivial_iff, gaugeMatrix_apply]
  simpa [GaugeGroup.k1] using four_k1

theorem gaugeLift_k2 : gaugeLift GaugeGroup.k2 = 1 := by
  rw [trivial_iff, gaugeMatrix_apply]
  simpa [GaugeGroup.k2] using four_k2

/-- The effective gauge action. -/
def gauge : GaugeGroup →G (Spinor ≃L[ℝ] Spinor) := GaugeGroup.lift gaugeLift gaugeLift_k1 gaugeLift_k2

theorem gauge_proj (g : CoveringGaugeGroup) : gauge (GaugeGroup.proj g) = gaugeLift g :=
  GaugeGroup.lift_proj _ _ _ g

theorem gauge_injective : Function.Injective gauge := by
  rw [injective_iff_map_eq_one]
  intro g
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, trivial_iff, gaugeMatrix_apply, GaugeGroup.proj_eq_one]
  intro h
  rcases four_kernel h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · left; apply CoveringGaugeGroup.ext
    · intro j; fin_cases j <;> simp [a,b,c]
    · simp [d]
  · right; left; apply CoveringGaugeGroup.ext
    · intro j; fin_cases j <;> simp [a,b,c, GaugeGroup.k1]
    · simp [d, GaugeGroup.k1]
  · right; right; left; apply CoveringGaugeGroup.ext
    · intro j; fin_cases j <;> simp [a,b,c, GaugeGroup.k2]
    · simp [d, GaugeGroup.k2]
  · right; right; right; apply CoveringGaugeGroup.ext
    · intro j; fin_cases j <;> simp [a,b,c, GaugeGroup.k1, GaugeGroup.k2]
    · simp [d, GaugeGroup.k1, GaugeGroup.k2]

@[simp] theorem gauge_z (v : Spinor) : gauge GaugeGroup.z v = -v := by
  have h : gaugeMatrix GaugeGroup.zLift = -1 := by
    rw [gaugeMatrix_apply]
    simpa [GaugeGroup.zLift] using four_z
  rw [← GaugeGroup.proj_zLift, gauge_proj, gaugeLift_eq, gaugeLift0_def, h, map_neg, operator_one]
  rfl

theorem gauge_circle (z : Circle) (v : Spinor) :
    gauge (GaugeGroup.circle z) v = tri v + (z : ℂ) • plus v + conj (z : ℂ) • minus v := by
  rw [← GaugeGroup.proj_circle, gauge_proj, gaugeLift_circle]

theorem gauge_triFlip (v : Spinor) :
    gauge GaugeGroup.triFlip v = -tri v + charged v := by
  rw [GaugeGroup.triFlip, map_mul]
  change gauge GaugeGroup.z (gauge (GaugeGroup.circle (-1)) v) = _
  rw [gauge_z, gauge_circle,
    ← plus_add_minus]
  simp only [Circle.coe_neg, Circle.coe_one, map_neg, map_one, neg_smul, one_smul]
  abel

theorem gauge_C_charged (p : Sp1) (v : Spinor) :
    gauge (GaugeGroup.node 2 p) (charged v) = charged v := by
  rw [← GaugeGroup.proj_incl, gauge_proj, gaugeLift_C_charged]

theorem gauge_smul (g : GaugeGroup) (z : ℂ) (v : Spinor) :
    gauge g (z • v) = z • gauge g v := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_smul]

theorem gauge_j (g : GaugeGroup) (v : Spinor) :
    gauge g (j v) = j (gauge g v) := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_j]

theorem gauge_scalar (g : GaugeGroup) (q : ℍ) (v : Spinor) :
    gauge g (scalar q v) = scalar q (gauge g v) := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_scalar]

theorem gauge_spin (g : GaugeGroup) (p : Sp1) (v : Spinor) :
    gauge g (spin p v) = spin p (gauge g v) := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_spin]

@[simp] theorem inner_gauge (g : GaugeGroup) (v w : Spinor) :
    inner ℂ (gauge g v) (gauge g w) = inner ℂ v w := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, inner_gaugeLift]

@[simp] theorem real_inner_gauge (g : GaugeGroup) (v w : Spinor) :
    inner ℝ (gauge g v) (gauge g w) = inner ℝ v w := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, real_inner_gaugeLift]

@[simp] theorem norm_gauge (g : GaugeGroup) (v : Spinor) :
    ‖gauge g v‖ = ‖v‖ := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, norm_gaugeLift]

@[simp] theorem omega_gauge (g : GaugeGroup) (v w : Spinor) :
    omega (gauge g v) (gauge g w) = omega v w := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, omega_gaugeLift]

theorem gauge_tri (g : GaugeGroup) (v : Spinor) :
    gauge g (tri v) = tri (gauge g v) := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_tri]

theorem gauge_charged (g : GaugeGroup) (v : Spinor) :
    gauge g (charged v) = charged (gauge g v) := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_charged]

theorem gauge_plus (g : GaugeGroup) (v : Spinor) :
    gauge g (plus v) = plus (gauge g v) := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_plus]

theorem gauge_minus (g : GaugeGroup) (v : Spinor) :
    gauge g (minus v) = minus (gauge g v) := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj, gaugeLift_minus]

end Yamabe.Monopole.Spinor

end

end OAI
