module
public import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms

namespace OAI

public section

namespace Yamabe.Monopole.SpinGaugeGroup
open Yamabe.Manifolds

@[simp]
theorem unspin_proj (s : Spin4) (g : GaugeGroup) : unspin s (proj (s, g)) = g := by
  simp [unspin, ← spin_mul_gauge]

theorem proj_unspin {s : Spin4} {k : SpinGaugeGroup} (h : rot k = Spin4.rot s) :
    proj (s, unspin s k) = k := by
  rw [← spin_mul_gauge, unspin, gauge_vert_of_rot_eq_one]
  · simp
  · simp [h]

@[simp] theorem unspin_one (k : SpinGaugeGroup) : unspin 1 k = vert k := by simp [unspin]

variable {X : Type} [TopologicalSpace X] [Space X]
  {n : ℕ∞} {a : X → Spin4} {g : X → GaugeGroup} {s : Set X} {x : X}

theorem sw_unspin {k : X → SpinGaugeGroup} (ha : SmoothWithin n a s x) (hk : SmoothWithin n k s x) :
    SmoothWithin n (fun y => unspin (a y) (k y)) s x := by
  have hp : SmoothWithin n (spin ∘ a) s x := (spin.smooth.of_le le_top _).comp_smoothWithin ha
  exact (smooth_vert.of_le le_top _).comp_smoothWithin (hp.ginv.gmul hk)

theorem sw_proj_pair (ha : SmoothWithin n a s x) :
    SmoothWithin n (fun y => proj (a y, g y)) s x ↔ SmoothWithin n g s x := by
  constructor
  · intro h
    simpa only [unspin_proj] using sw_unspin ha h
  · intro h
    exact (proj.smooth.of_le le_top _).comp_smoothWithin (ha.prodMk h)

end Yamabe.Monopole.SpinGaugeGroup

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X Y : Type}

/-! ## Rotation projection -/

section

@[simp] theorem spinRot_one : (1 : Bundle X Spin4).spinRot = 1 := push_one Spin4.rot

theorem spinRot_pull (B : Bundle X Spin4) (f : Y → X) : (B.pull f).spinRot = B.spinRot.pull f := rfl

variable [TopologicalSpace X] [Space X]
  {B C : Bundle X Spin4} {n : ℕ∞} {u : X → Spin4} {s : Set X} {x : X}

@[aos]
theorem RegularWithin.spinRot (h : B.RegularWithin n s x) : B.spinRot.RegularWithin n s x :=
  h.push Spin4.rot

@[aos]
theorem SmoothBundleMapWithin.spinRot (h : B.SmoothBundleMapWithin C n u s x) :
    B.spinRot.SmoothBundleMapWithin C.spinRot n (Spin4.rot ∘ u) s x :=
  h.push Spin4.rot

end

/-! ## Bundle identities -/

section

variable (S : Bundle X Spin4) (R : Bundle X GaugeGroup) (B : Bundle X SpinGaugeGroup)

@[simp] theorem rotationBundle_spinCombine : (S.spinCombine R).rotationBundle = S.spinRot := by
  ext; simp

@[simp] theorem adjointGaugeBundle_spinCombine : (S.spinCombine R).adjointGaugeBundle = R.push AdjointGaugeGroup.proj := by
  ext; simp

theorem one_spinCombine : spinCombine 1 R = R.push SpinGaugeGroup.gauge := by
  ext; simp

theorem spinCombine_one : S.spinCombine 1 = S.push SpinGaugeGroup.spin := by
  ext; simp

theorem one_spinExtract : spinExtract 1 B = B.push SpinGaugeGroup.vert := by
  ext; simp

@[simp] theorem spinExtract_spinCombine : S.spinExtract (S.spinCombine R) = R := by
  ext; simp

theorem pull_spinCombine (f : Y → X) :
    (S.spinCombine R).pull f = (S.pull f).spinCombine (R.pull f) := rfl

theorem pull_spinExtract (f : Y → X) :
    (S.spinExtract B).pull f = (S.pull f).spinExtract (B.pull f) := rfl

@[simp] theorem push_vert_gauge : (R.push SpinGaugeGroup.gauge).push SpinGaugeGroup.vert = R := by
  ext; simp

theorem rotationBundle_push_gauge : (R.push SpinGaugeGroup.gauge).rotationBundle = 1 := by
  ext; simp

theorem adjointGaugeBundle_push_gauge :
    (R.push SpinGaugeGroup.gauge).adjointGaugeBundle = R.push AdjointGaugeGroup.proj := by
  ext; simp

end

variable {S S' : Bundle X Spin4} {R R' : Bundle X GaugeGroup} {B B' : Bundle X SpinGaugeGroup}

theorem spinCombine_spinExtract (h : B.rotationBundle = S.spinRot) :
    S.spinCombine (S.spinExtract B) = B := by
  ext x y
  rw [frame_spinCombine, frame_spinExtract]
  apply SpinGaugeGroup.proj_unspin
  change B.rotationBundle.frame x y = S.spinRot.frame x y
  rw [h]

theorem push_gauge_vert (h : B.rotationBundle = 1) :
    (B.push SpinGaugeGroup.vert).push SpinGaugeGroup.gauge = B := by
  rw [← one_spinCombine, ← one_spinExtract]
  exact spinCombine_spinExtract (by rw [h, spinRot_one])

/-! ## Regularity -/

variable [TopologicalSpace X] [Space X] {n : ℕ∞}
  {a : X → Spin4} {g : X → GaugeGroup} {s : Set X} {x : X}

@[aos]
theorem smoothFrameWithin_spinCombine (ha : S.SmoothFrameWithin n a s x) :
    (S.spinCombine R).SmoothFrameWithin n (fun y => SpinGaugeGroup.proj (a y, g y)) s x ↔
    R.SmoothFrameWithin n g s x := by
  simp only [SmoothFrameWithin, frame_spinCombine, ← map_inv, ← map_mul]
  exact SpinGaugeGroup.sw_proj_pair ha.smoothWithin

@[aos]
theorem smoothBundleMapWithin_spinCombine (ha : S.SmoothBundleMapWithin S' n a s x) :
    (S.spinCombine R).SmoothBundleMapWithin (S'.spinCombine R') n (fun y => SpinGaugeGroup.proj (a y, g y)) s x ↔
    R.SmoothBundleMapWithin R' n g s x := by
  simp only [SmoothBundleMapWithin, frame_spinCombine, ← map_inv, ← map_mul]
  exact SpinGaugeGroup.sw_proj_pair ha.smoothWithin

@[aos]
theorem RegularWithin.spinCombine (hS : S.RegularWithin n s x) (hR : R.RegularWithin n s x) :
    (S.spinCombine R).RegularWithin n s x :=
  (hS.prod hR).push SpinGaugeGroup.proj

@[aos]
theorem RegularWithin.of_spinCombine (hB : (S.spinCombine R).RegularWithin n s x)
    (hS : S.RegularWithin n s x) :
    R.RegularWithin n s x := by
  have norm {y : X} (hs : S.frame y y = 1) (hb : (S.spinCombine R).frame y y = 1) :
      R.frame y y = 1 := by
    apply SpinGaugeGroup.gauge_injective
    simpa [hs] using hb

  refine ⟨norm hS.self hB.self, ?_⟩
  filter_upwards [hS.2, hB.2] with y hs hb
  exact ⟨norm hs.1 hb.1, (smoothFrameWithin_spinCombine hs.2).mp hb.2⟩

@[aos]
theorem RegularWithin.spinExtract (hS : S.RegularWithin n s x) (hB : B.RegularWithin n s x)
    (h : B.rotationBundle = S.spinRot) :
    (S.spinExtract B).RegularWithin n s x := by
  apply RegularWithin.of_spinCombine _ hS
  rwa [spinCombine_spinExtract h]

@[aos]
theorem RegularWithin.push_vert (hB : B.RegularWithin n s x) (h : B.rotationBundle = 1) :
    (B.push SpinGaugeGroup.vert).RegularWithin n s x := by
  rw [← one_spinExtract]
  exact RegularWithin.spinExtract regularWithin_one hB (by rw [h, spinRot_one])

/-! ## Gauge correspondence -/

@[aos]
theorem smoothBundleMapWithin_spinCombine_gauge (S : Bundle X Spin4) :
    (S.spinCombine R).SmoothBundleMapWithin (S.spinCombine R') n (SpinGaugeGroup.gauge ∘ g) s x ↔ R.SmoothBundleMapWithin R' n g s x := by
  have ha : S.SmoothBundleMapWithin S n (fun _ => 1) s x := smoothBundleMapWithin_one
  simpa only [SpinGaugeGroup.proj_inr, Function.comp_def] using
    smoothBundleMapWithin_spinCombine (R := R) (R' := R') (g := g) ha

theorem spinGaugeOn_iff (S : Bundle X Spin4) :
    (S.spinCombine R).GaugeOn (S.spinCombine R') n (SpinGaugeGroup.gauge ∘ g) s ↔ R.SmoothBundleMapOn R' n g s :=
  ⟨fun h y hy => (smoothBundleMapWithin_spinCombine_gauge S).mp (h.smoothBundleMapOn y hy),
   fun h => ⟨fun y hy => (smoothBundleMapWithin_spinCombine_gauge S).mpr (h y hy), fun _ _ => SpinGaugeGroup.rot_gauge _⟩⟩

theorem spinGauge_iff (S : Bundle X Spin4) :
    (S.spinCombine R).Gauge (S.spinCombine R') n (SpinGaugeGroup.gauge ∘ g) ↔ R.SmoothBundleMap R' n g := by
  rw [← gaugeOn_univ, spinGaugeOn_iff, smoothBundleMapOn_univ]

variable {u : X → SpinGaugeGroup}

theorem GaugeOn.of_spinCombine
    (hu : (S.spinCombine R).GaugeOn (S.spinCombine R') n u s) :
    R.SmoothBundleMapOn R' n (SpinGaugeGroup.vert ∘ u) s :=
  (spinGaugeOn_iff S).mp (hu.congr fun y hy => SpinGaugeGroup.gauge_vert_of_rot_eq_one (hu.rotationBundle y hy))

theorem Gauge.of_spinCombine
    (hu : (S.spinCombine R).Gauge (S.spinCombine R') n u) :
    R.SmoothBundleMap R' n (SpinGaugeGroup.vert ∘ u) :=
  smoothBundleMapOn_univ.mp hu.gaugeOn.of_spinCombine

theorem GaugeOn.spinExtract (hu : B.GaugeOn B' n u s)
    (h : B.rotationBundle = S.spinRot) (h' : B'.rotationBundle = S.spinRot) :
    (S.spinExtract B).SmoothBundleMapOn (S.spinExtract B') n (SpinGaugeGroup.vert ∘ u) s := by
  apply GaugeOn.of_spinCombine (S := S)
  rwa [spinCombine_spinExtract h, spinCombine_spinExtract h']

theorem Gauge.spinExtract (hu : B.Gauge B' n u)
    (h : B.rotationBundle = S.spinRot) (h' : B'.rotationBundle = S.spinRot) :
    (S.spinExtract B).SmoothBundleMap (S.spinExtract B') n (SpinGaugeGroup.vert ∘ u) :=
  smoothBundleMapOn_univ.mp (hu.gaugeOn.spinExtract h h')

end Yamabe.Manifolds.Bundle

end

end OAI
