module
public import OAI.Yamabe.Monopole.OrbitStabilizers
public import OAI.Yamabe.Monopole.SpinorGauge
import OAI.Yamabe.Monopole.OrbitClassification
import OAI.Yamabe.Monopole.OrbitWeights
public import OAI.Yamabe.Monopole.OrbitDecomposition
public import OAI.Yamabe.Monopole.OrbitLift

namespace OAI

/-! Freeness of Gauge on the regular orbit. A stabilizer preserves
grade so lies in the diagonal torus; the occupied weights then determine
its lift up to the kernel (see `phased_fixed`). -/

public noncomputable section
namespace Yamabe.Monopole.Orbit

open CalibratedOrbit CoveringGaugeGroup Spinor

private theorem diagonal {g : CoveringGaugeGroup} (h : ad g regularOrbit.grade = regularOrbit.grade) :
    g ∈ DiagonalTorus.lift.range := by
  rw [← LiftedCentralizer.empty, mem_CenLift]
  intro k _
  apply (Sp1.ad_Z_eq_iff _).mp
  have hk : GaugeAlgebra.pr k regularOrbit.grade = ImaginaryQuaternion.Z := by
    rw [grade_lie, TorusAngles.pr_lie]
    fin_cases k <;> simp [orbitWeightAngles]
  rw [← hk, ← pr_ad, h]

private theorem signed {a b : Circle}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    GaugeGroup.proj (DiagonalTorus.lift ![a,b,a*b,a]) = 1 := by
  rw [GaugeGroup.proj_eq_one]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  case' inl.inl => left
  case' inl.inr => right; right; left
  case' inr.inl => right; left
  case' inr.inr => right; right; right
  all_goals
    apply CoveringGaugeGroup.ext
    · intro k; fin_cases k <;> simp [GaugeGroup.k1, GaugeGroup.k2, Sp1.diag_neg]
    · simp [GaugeGroup.k1, GaugeGroup.k2]

theorem reg_free (g : GaugeGroup) (h : gauge g regularOrbit.v = regularOrbit.v) : g = 1 := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [gauge_proj] at h
  obtain ⟨d,rfl⟩ := diagonal (ad_grade regularOrbit g h)
  rw [gaugeLift_eq] at h
  have hd : phased d regularOrbit.coord = regularOrbit.coord := by
    rw [← toMomentCoordinates_phased, h, toMomentCoordinates_v]
  obtain ⟨a,b,ha,hb,rfl⟩ := phased_fixed d hd
  exact signed ha hb

end Yamabe.Monopole.Orbit

end
end OAI

namespace OAI

public section
namespace Yamabe.Monopole.CalibratedOrbit

theorem reg_free (g : GaugeGroup) (h : Spinor.gauge g regularOrbit.v = regularOrbit.v) : g = 1 :=
  Orbit.reg_free g h

end Yamabe.Monopole.CalibratedOrbit

end
end OAI

namespace OAI

public section
namespace Yamabe.Monopole
open Metric

namespace CalibratedOrbit

theorem mem_orbit_gauge (i : CalibratedOrbit) {x : Spinor} :
    x ∈ i.orbit ↔ ∃ g : GaugeGroup, Spinor.gauge g i.v = x := by
  rw [mem_orbit]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨GaugeGroup.proj g, by rw [Spinor.gauge_proj]⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
    exact ⟨g, by rw [Spinor.gauge_proj]⟩

theorem gauge_mem (i : CalibratedOrbit) (g : GaugeGroup) {x : Spinor} (h : x ∈ i.orbit) :
    Spinor.gauge g x ∈ i.orbit := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [Spinor.gauge_proj]
  exact i.gaugeLift_mem _ h

theorem infDist_gauge (i : CalibratedOrbit) (g : GaugeGroup) (x : Spinor) :
    infDist (Spinor.gauge g x) i.orbit = infDist x i.orbit := by
  obtain ⟨g,rfl⟩ := GaugeGroup.proj_surjective g
  rw [Spinor.gauge_proj, infDist_gaugeLift]

private theorem action_mul (g h : GaugeGroup) (x : Spinor) :
    Spinor.gauge (g*h) x = Spinor.gauge g (Spinor.gauge h x) := by
  rw [map_mul]; rfl

theorem reg_gauge_injective :
    Function.Injective (fun g : GaugeGroup => Spinor.gauge g regularOrbit.v) := by
  intro g h eq
  change Spinor.gauge g _ = Spinor.gauge h _ at eq
  apply inv_mul_eq_one.mp
  apply reg_free
  rw [action_mul, ← eq, ← action_mul, inv_mul_cancel, map_one]
  rfl

theorem reg_orbit_gauge_injective {x : Spinor} (hx : x ∈ regularOrbit.orbit) :
    Function.Injective (fun g : GaugeGroup => Spinor.gauge g x) := by
  obtain ⟨k,rfl⟩ := regularOrbit.mem_orbit_gauge.mp hx
  intro g h eq
  have gh : g * k = h * k := reg_gauge_injective (by
    change Spinor.gauge _ _ = Spinor.gauge _ _
    rw [action_mul, action_mul]
    exact eq)
  exact mul_right_cancel gh

end CalibratedOrbit
namespace Spinor

theorem distRegularOrbit_gauge (g : GaugeGroup) (x : Spinor) :
    distRegularOrbit (gauge g x) = x.distRegularOrbit := CalibratedOrbit.regularOrbit.infDist_gauge g x

theorem distCalibratedOrbits_gauge (g : GaugeGroup) (x : Spinor) :
    distCalibratedOrbits (gauge g x) = x.distCalibratedOrbits :=
  CalibratedOrbit.distCalibratedOrbits_congr _ _ id Function.surjective_id (fun i => i.infDist_gauge g x)

end Spinor
end Yamabe.Monopole
end

end OAI
