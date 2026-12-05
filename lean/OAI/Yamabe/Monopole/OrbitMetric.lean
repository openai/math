module
public import OAI.Yamabe.Monopole.OrbitDecomposition
import Mathlib.Tactic.Linarith

namespace OAI

/-! Orbit topology, distances, and symmetries. -/

public section
namespace Yamabe.Monopole

open Metric

namespace CalibratedOrbit

theorem v_mem (i : CalibratedOrbit) : i.v ∈ i.orbit := by
  exact ⟨1, by simp only [map_one]; rfl⟩

theorem orbit_nonempty (i : CalibratedOrbit) : i.orbit.Nonempty := ⟨_,i.v_mem⟩
theorem orbit_isCompact (i : CalibratedOrbit) : IsCompact i.orbit :=
  isCompact_range (Spinor.continuous_gaugeLift0_apply i.v)
theorem orbit_isClosed (i : CalibratedOrbit) : IsClosed i.orbit := i.orbit_isCompact.isClosed

theorem subset_all (i : CalibratedOrbit) : i.orbit ⊆ all := Set.subset_iUnion _ i
theorem mem_all {x : Spinor} : x ∈ all ↔ ∃ i : CalibratedOrbit, x ∈ i.orbit := Set.mem_iUnion

theorem all_nonempty : all.Nonempty := regularOrbit.orbit_nonempty.mono regularOrbit.subset_all
theorem all_isCompact : IsCompact all := isCompact_iUnion orbit_isCompact
theorem all_isClosed : IsClosed all := all_isCompact.isClosed

theorem norm_eq_one (i : CalibratedOrbit) {x : Spinor} (h : x ∈ i.orbit) : ‖x‖ = 1 := by
  rcases h with ⟨g,rfl⟩
  rw [Spinor.norm_gaugeLift0, norm_v]

theorem norm_all {x : Spinor} (h : x ∈ all) : ‖x‖ = 1 := by
  obtain ⟨i,hi⟩ := mem_all.mp h
  exact i.norm_eq_one hi

theorem infDist_eq_zero (i : CalibratedOrbit) {x : Spinor} :
    infDist x i.orbit = 0 ↔ x ∈ i.orbit :=
  (i.orbit_isClosed.mem_iff_infDist_zero i.orbit_nonempty).symm

theorem closest (i : CalibratedOrbit) (x : Spinor) :
    ∃ y ∈ i.orbit, infDist x i.orbit = dist x y :=
  i.orbit_isCompact.exists_infDist_eq_dist i.orbit_nonempty x

theorem closest_all (x : Spinor) : ∃ y ∈ all, x.distCalibratedOrbits = dist x y :=
  all_isCompact.exists_infDist_eq_dist all_nonempty x

theorem distCalibratedOrbits_le (i : CalibratedOrbit) (x : Spinor) :
    x.distCalibratedOrbits ≤ infDist x i.orbit :=
  infDist_le_infDist_of_subset i.subset_all i.orbit_nonempty

theorem exists_distCalibratedOrbits (x : Spinor) :
    ∃ i : CalibratedOrbit, x.distCalibratedOrbits = infDist x i.orbit := by
  obtain ⟨y,hy,he⟩ := closest_all x
  obtain ⟨i,hi⟩ := mem_all.mp hy
  exact ⟨i, (i.distCalibratedOrbits_le x).antisymm (he ▸ infDist_le_dist_of_mem hi)⟩

theorem separation :
    ∃ r : ℝ, 0 < r ∧ ∀ i j : CalibratedOrbit, ∀ x : Spinor,
      infDist x i.orbit ≤ r → infDist x j.orbit ≤ r → i = j := by
  let J := {p : CalibratedOrbit × CalibratedOrbit // p.1 ≠ p.2}
  let K (p : J) := p.val.1.orbit ×ˢ p.val.2.orbit
  have kc : IsCompact (⋃ p, K p) :=
    isCompact_iUnion (fun p => p.val.1.orbit_isCompact.prod p.val.2.orbit_isCompact)
  have kn : (⋃ p, K p).Nonempty :=
    (regularOrbit.orbit_nonempty.prod plus.orbit_nonempty).mono
      (Set.subset_iUnion K ⟨(regularOrbit,plus), by decide⟩)
  obtain ⟨⟨a,b⟩,hab,hm⟩ :=
    kc.exists_isMinOn kn (continuous_fst.dist continuous_snd).continuousOn
  have hp : 0 < dist a b := by
    obtain ⟨p,ha,hb⟩ := Set.mem_iUnion.mp hab
    apply dist_pos.mpr
    rintro rfl
    exact Set.disjoint_left.mp (orbit_disjoint p.property) ha hb
  refine ⟨dist a b / 3, by linarith, fun i j x hi hj => ?_⟩
  by_contra ne
  obtain ⟨y,hy,ey⟩ := i.closest x
  obtain ⟨z,hz,ez⟩ := j.closest x
  have hyz : dist a b ≤ dist y z :=
    hm (show (y,z) ∈ ⋃ p, K p from Set.mem_iUnion.mpr ⟨⟨(i,j),ne⟩,hy,hz⟩)
  linarith [dist_triangle y x z, dist_comm y x]

theorem distCalibratedOrbits_eq_small :
    ∃ r : ℝ, 0 < r ∧ ∀ i : CalibratedOrbit, ∀ x : Spinor,
      infDist x i.orbit ≤ r → x.distCalibratedOrbits = infDist x i.orbit := by
  obtain ⟨r,hr,sep⟩ := separation
  refine ⟨r,hr,fun i x hi => ?_⟩
  obtain ⟨j,hj⟩ := exists_distCalibratedOrbits x
  rw [sep i j x hi (hj ▸ (i.distCalibratedOrbits_le x).trans hi)]
  exact hj

/-! Symmetries -/

theorem gaugeLift0_mem (i : CalibratedOrbit) (g : CoveringGaugeGroup) {x : Spinor} (h : x ∈ i.orbit) :
    Spinor.gaugeLift0 g x ∈ i.orbit := by
  rcases h with ⟨f,rfl⟩
  exact ⟨g*f, by simp only [map_mul]; rfl⟩

theorem phase_mem (i : CalibratedOrbit) (z : Circle) {x : Spinor} (h : x ∈ i.orbit) :
    (z:ℂ) • x ∈ i.orbit := by
  rcases h with ⟨g,rfl⟩
  rw [← Spinor.gaugeLift0_smul, ← phase_v0]
  exact i.gaugeLift0_mem g (i.gaugeLift0_mem _ i.v_mem)

theorem neg_mem (i : CalibratedOrbit) {x : Spinor} (h : x ∈ i.orbit) :
    -x ∈ i.orbit := by simpa using i.phase_mem (-1) h

theorem j_mem (i : CalibratedOrbit) {x : Spinor} (h : x ∈ i.orbit) :
    Spinor.j x ∈ i.rev.orbit := by
  rcases h with ⟨g,rfl⟩
  have hj := i.rev.j_v0
  rw [rev_rev] at hj
  rw [← Spinor.gaugeLift0_j, ← hj]
  exact i.rev.gaugeLift0_mem g (i.rev.gaugeLift0_mem _ i.rev.v_mem)

theorem infDist_gaugeLift0 (i : CalibratedOrbit) (g : CoveringGaugeGroup) (x : Spinor) :
    infDist (Spinor.gaugeLift0 g x) i.orbit = infDist x i.orbit := by
  have hg : Isometry (Spinor.gaugeLift0 g) := Isometry.of_dist_eq (by
    intro a b; rw [dist_eq_norm, ← map_sub, Spinor.norm_gaugeLift0, ← dist_eq_norm])
  have he : Spinor.gaugeLift0 g '' i.orbit = i.orbit := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩; exact i.gaugeLift0_mem _ hy
    · intro y hy
      refine ⟨_,i.gaugeLift0_mem g⁻¹ hy,?_⟩
      change (Spinor.gaugeLift0 g * Spinor.gaugeLift0 g⁻¹) y = y
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [← infDist_image (x:=x) hg, he]

theorem infDist_phase (i : CalibratedOrbit) (z : Circle) (x : Spinor) :
    infDist ((z:ℂ) • x) i.orbit = infDist x i.orbit := by
  have hg : Isometry (fun y : Spinor => (z:ℂ) • y) := Isometry.of_dist_eq (by
    intro a b; rw [dist_eq_norm, ← smul_sub, norm_smul]; simp [dist_eq_norm])
  have he : (fun y : Spinor => (z:ℂ) • y) '' i.orbit = i.orbit := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩; exact i.phase_mem _ hy
    · intro y hy
      refine ⟨_,i.phase_mem z⁻¹ hy,?_⟩
      change (z:ℂ) • ((z⁻¹:Circle):ℂ) • y = y
      rw [← mul_smul, ← Circle.coe_mul, mul_inv_cancel]
      simp
  rw [← infDist_image (x:=x) hg, he]

theorem infDist_j (i : CalibratedOrbit) (x : Spinor) :
    infDist (Spinor.j x) i.orbit = infDist x i.rev.orbit := by
  have hg : Isometry Spinor.j := Isometry.of_dist_eq (by
    intro a b; rw [dist_eq_norm, ← map_sub, Spinor.norm_j, ← dist_eq_norm])
  have he : Spinor.j '' i.rev.orbit = i.orbit := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩
      simpa only [rev_rev] using i.rev.j_mem hy
    · intro y hy
      exact ⟨_,i.rev.neg_mem (i.j_mem hy),by simp⟩
  rw [← infDist_image (x:=x) hg, he]

theorem distCalibratedOrbits_congr (x y : Spinor) (f : CalibratedOrbit → CalibratedOrbit)
    (surj : Function.Surjective f)
    (h : ∀ i, infDist y i.orbit = infDist x (f i).orbit) :
    y.distCalibratedOrbits = x.distCalibratedOrbits := by
  obtain ⟨i,hi⟩ := exists_distCalibratedOrbits x
  obtain ⟨j,hj⟩ := exists_distCalibratedOrbits y
  obtain ⟨a,rfl⟩ := surj i
  apply le_antisymm
  · rw [hi, ← h]; exact a.distCalibratedOrbits_le _
  · rw [hj, h]; exact (f j).distCalibratedOrbits_le _

end CalibratedOrbit

namespace Spinor

theorem distCalibratedOrbits_le_distRegularOrbit (x : Spinor) :
    x.distCalibratedOrbits ≤ x.distRegularOrbit :=
  CalibratedOrbit.regularOrbit.distCalibratedOrbits_le _

theorem distRegularOrbit_eq_distCalibratedOrbits_small :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Spinor, x.distRegularOrbit ≤ r → x.distRegularOrbit = x.distCalibratedOrbits := by
  obtain ⟨r,hr,h⟩ := CalibratedOrbit.distCalibratedOrbits_eq_small
  exact ⟨r,hr,fun x hx => (h .regularOrbit x hx).symm⟩

theorem distRegularOrbit_eq_zero {x : Spinor} :
    x.distRegularOrbit = 0 ↔ x ∈ CalibratedOrbit.regularOrbit.orbit :=
  CalibratedOrbit.regularOrbit.infDist_eq_zero

theorem distRegularOrbit_nonneg (x : Spinor) : 0 ≤ x.distRegularOrbit := infDist_nonneg

theorem lipschitz_distRegularOrbit : LipschitzWith 1 distRegularOrbit := lipschitz_infDist_pt _

theorem continuous_distRegularOrbit : Continuous distRegularOrbit :=
    lipschitz_distRegularOrbit.continuous

theorem distRegularOrbit_gaugeLift0 (g : CoveringGaugeGroup) (x : Spinor) :
    distRegularOrbit (gaugeLift0 g x) = x.distRegularOrbit :=
  CalibratedOrbit.regularOrbit.infDist_gaugeLift0 g x

theorem distRegularOrbit_phase (z : Circle) (x : Spinor) :
    distRegularOrbit ((z:ℂ) • x) = x.distRegularOrbit :=
  CalibratedOrbit.regularOrbit.infDist_phase z x

theorem distRegularOrbit_j (x : Spinor) : distRegularOrbit (j x) = x.distRegularOrbit :=
  CalibratedOrbit.regularOrbit.infDist_j x

theorem distCalibratedOrbits_eq_zero {x : Spinor} :
    x.distCalibratedOrbits = 0 ↔ x ∈ CalibratedOrbit.all :=
  (CalibratedOrbit.all_isClosed.mem_iff_infDist_zero CalibratedOrbit.all_nonempty).symm

theorem distCalibratedOrbits_nonneg (x : Spinor) : 0 ≤ x.distCalibratedOrbits := infDist_nonneg

theorem lipschitz_distCalibratedOrbits : LipschitzWith 1 distCalibratedOrbits :=
    lipschitz_infDist_pt _

theorem continuous_distCalibratedOrbits : Continuous distCalibratedOrbits :=
    lipschitz_distCalibratedOrbits.continuous

theorem distCalibratedOrbits_gaugeLift0 (g : CoveringGaugeGroup) (x : Spinor) :
    distCalibratedOrbits (gaugeLift0 g x) = x.distCalibratedOrbits :=
  CalibratedOrbit.distCalibratedOrbits_congr _ _ id Function.surjective_id (fun i => i.infDist_gaugeLift0 g x)

theorem distCalibratedOrbits_phase (z : Circle) (x : Spinor) :
    distCalibratedOrbits ((z:ℂ) • x) = x.distCalibratedOrbits :=
  CalibratedOrbit.distCalibratedOrbits_congr _ _ id Function.surjective_id (fun i => i.infDist_phase z x)

theorem distCalibratedOrbits_j (x : Spinor) : distCalibratedOrbits (j x) = x.distCalibratedOrbits :=
  CalibratedOrbit.distCalibratedOrbits_congr _ _ CalibratedOrbit.rev (fun i => ⟨_,i.rev_rev⟩) (fun i => i.infDist_j x)

end Spinor
end Yamabe.Monopole
end

end OAI
