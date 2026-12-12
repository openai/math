module

public import OAI.Yamabe.TorusCap.DiskBundle.Tube
public import OAI.Yamabe.TorusCap.BoundaryHolonomyLoop
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Normed.Module.Convex

/-! Generating loops and descent of parallel sections from the universal cover of the torus cap. -/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.DiskBundle.SpinBundle

open Manifolds

abbrev UniversalCover := Disk × ℝ × ℝ

def coverProjection (x : UniversalCover) : DiskBundle := (x.1, x.2.1, x.2.2)

def coverSection (x : DiskBundle) : UniversalCover := (x.1, circleLog x.2.1, circleLog x.2.2)

theorem coverProjection_coverSection (x : DiskBundle) : coverProjection
    (coverSection x) = x := by simp [coverProjection, coverSection]

theorem coverProjection_surjective : Function.Surjective coverProjection := fun x => ⟨coverSection x, coverProjection_coverSection x⟩

def deckA (x : UniversalCover) : UniversalCover := (x.1, x.2.1 + 1, x.2.2)
def deckB (x : UniversalCover) : UniversalCover := (x.1, x.2.1, x.2.2 + 1)

theorem coverProjection_deckA : coverProjection ∘ deckA = coverProjection := by
  funext x
  simp [coverProjection, deckA]

theorem coverProjection_deckB : coverProjection ∘ deckB = coverProjection := by
  funext x
  simp [coverProjection, deckB]

/-- Descend from upstairs by checking periodicity in both deck directions. -/
theorem descend {G : Type} (f : UniversalCover → G) (hA : f ∘ deckA = f) (hB : f ∘ deckB = f) :
    ∃ g : DiskBundle → G, g ∘ coverProjection = f := by
  refine ⟨f ∘ coverSection, ?_⟩
  funext x
  have pa : Function.Periodic (fun s => f (x.1, s, (coverSection (coverProjection x)).2.2)) 1 :=
    fun s => congrFun hA (x.1, s, _)
  have pb : Function.Periodic (fun s => f (x.1, x.2.1, s)) 1 :=
    fun s => congrFun hB (x.1, _, s)
  exact (congrArg pa.lift (coe_circleLog (coverProjection x).2.1)).trans
    (congrArg pb.lift (coe_circleLog (coverProjection x).2.2))

def base (u : Disk) : UniversalCover := (u, 0, 0)

private def ramp (t : ℝ) := (1 - Real.cos (Real.pi * t)) / 2

@[no_expose] def slide (u v : Disk) (t : ℝ) : Disk :=
  ⟨(1 - ramp t) • u.1 + ramp t • v.1, by
    have hcv : Convex ℝ {z : ℂ | ‖z‖ ≤ 1} := by
      simpa only [Metric.closedBall, dist_zero_right]
        using convex_closedBall (0 : ℂ) 1
    apply hcv u.2 v.2
    · dsimp [ramp]; linarith [Real.neg_one_le_cos (Real.pi * t)]
    · dsimp [ramp]; linarith [Real.cos_le_one (Real.pi * t)]
    · ring⟩

theorem slide_val (u v : Disk) (t : ℝ) :
    (slide u v t).1 =
      (1 - (1 - Real.cos (Real.pi * t)) / 2) • u.1 + ((1 - Real.cos (Real.pi * t)) / 2) • v.1 :=
  by rfl

theorem slide_self (u : Disk) (t : ℝ) : slide u u t = u := by
  apply Subtype.ext
  rw [slide_val, ← add_smul, sub_add_cancel, one_smul]

/-- Path from basepoint to x. Smooth also in x.
In disk factor use cosine easing so path extends smoothly for all real time. -/
def ray (u : Disk) (x : UniversalCover) (t : ℝ) : UniversalCover :=
    (slide u x.1 t, t * x.2.1, t * x.2.2)

theorem ray_zero (u x) : ray u x 0 = base u := by simp [ray, base, slide, ramp]

theorem ray_one (u x) : ray u x 1 = x := by
  have : ramp 1 = 1 := by norm_num [ramp]
  simp [ray, slide, this]

theorem ray_base (u : Disk) (t : ℝ) : ray u (base u) t = base u := by
  simp [ray, base, slide_self]

theorem ray_deckA (u : Disk) (t : ℝ) : ray u (deckA (base u)) t = (u, t, 0) := by
  simp [ray, base, deckA, slide_self]

theorem ray_deckB (u : Disk) (t : ℝ) : ray u (deckB (base u)) t = (u, 0, t) := by
  simp [ray, base, deckB, slide_self]

-- Generating loops: at disk center these are core loops;
-- at `edge` these are seam loops.
def pathA (u : Disk) : ℝ → DiskBundle := coverProjection ∘ ray u (deckA (base u))
def pathB (u : Disk) : ℝ → DiskBundle := coverProjection ∘ ray u (deckB (base u))

def origin : Disk := ⟨0, by simp⟩

theorem base_origin : coverProjection (base origin) = core 0 := by
  simp [coverProjection, base, origin, core]

theorem pathA_origin : pathA origin = core ∘ CoreTorus.loopA := by
  funext t
  rw [pathA, Function.comp_apply, ray_deckA, coverProjection, AddCircle.coe_zero]
  rfl

theorem pathB_origin : pathB origin = core ∘ CoreTorus.loopB := by
  funext t
  rw [pathB, Function.comp_apply, ray_deckB, coverProjection, AddCircle.coe_zero]
  rfl

def edge : Disk := ⟨1, by simp⟩

private theorem mid_edge (p : Slope) (y : Tor3) (hy : y 1 = 0) :
    (tube p).centralSlice y = (edge, y 0, y 2) := by
  apply val_injective
  rw [Tube.centralSlice, val_tube (mem_tube_domain.mpr ⟨le_rfl, by norm_num⟩)]
  simp [markedPolar, polar, reverseRadius, hy, val, diskCoordinate, edge]

theorem base_edge (p : Slope) : coverProjection (base edge) = (tube p).centralSlice 0 := by
  rw [mid_edge _ _ rfl]
  simp [coverProjection, base]

theorem pathA_edge (p : Slope) :
    pathA edge = (tube p).centralSlice ∘ yLoop (Pi.single 0 1) 0 := by
  funext t
  rw [pathA, Function.comp_apply, Function.comp_apply, ray_deckA, yLoop_single, zero_add]
  rw [mid_edge _ _ (by simp)]
  simp [coverProjection]

theorem pathB_edge (p : Slope) :
    pathB edge = (tube p).centralSlice ∘ yLoop (Pi.single 2 1) 0 := by
  funext t
  rw [pathB, Function.comp_apply, Function.comp_apply, ray_deckB, yLoop_single, zero_add]
  rw [mid_edge _ _ (by simp)]
  simp [coverProjection]

/-- Meridian (lifts to a closed loop upstairs). -/
def mer (p : Slope) : ℝ → DiskBundle :=
  (tube p).centralSlice ∘ yLoop ![(p.multiplicity : ℤ), -1, (p.index : ℤ)] 0

def merLift (p : Slope) (t : ℝ) : UniversalCover := ((mer p t).1, 0, 0)

theorem merLift_one (p : Slope) : merLift p 1 = merLift p 0 := by simp [merLift, mer]

theorem coverProjection_merLift (p : Slope) : coverProjection ∘ merLift p = mer p := by
  funext t
  apply Prod.ext
  · rfl
  rw [Function.comp_apply, merLift, coverProjection, mer, Function.comp_apply]
  set y := yLoop ![(p.multiplicity : ℤ), -1, (p.index : ℤ)] 0 t
  change ((↑(0 : ℝ), ↑(0 : ℝ)) : CoreTorus) = (y 0 + p.multiplicity • y 1, y 2 + p.index • y 1)
  have y0 : y 0 = p.multiplicity • (t : UnitAddCircle) := by
    simp [y, yLoop_apply, mul_comm t, ← nsmul_eq_mul]
  have y1 : y 1 = -(t : UnitAddCircle) := by simp [y, yLoop_apply]
  have y2 : y 2 = p.index • (t : UnitAddCircle) := by
    simp [y, yLoop_apply, mul_comm t, ← nsmul_eq_mul]
  simp [y0, y1, y2]

/-! ## Smoothness and monodromy -/

theorem smooth_coverProjection : Smooth ⊤ coverProjection :=
  smooth_fst.prodMk ((smooth_coe_circle.comp smooth_snd.fst).prodMk (smooth_coe_circle.comp smooth_snd.snd))

/-- Set-theoretic section smooth at a specified point. -/
theorem localLift (x : DiskBundle) :
    ∃ f : DiskBundle → UniversalCover, SmoothAt ⊤ f x ∧ coverProjection ∘ f = id := by
  let sec (a b : UnitAddCircle) := coord a b + circleLog a
  have hs (a : UnitAddCircle) : SmoothAt ⊤ (sec a) a :=
    SmoothAt.add (smoothWithin_coord_circle (by simp)) smoothAt_const
  refine ⟨fun y => (y.1, sec x.2.1 y.2.1, sec x.2.2 y.2.2), ?_, ?_⟩
  · exact smoothAt_fst.prodMk (((hs _).comp smoothAt_snd.fst).prodMk ((hs _).comp smoothAt_snd.snd))
  · funext y
    simp [coverProjection, sec, coord_circle]

theorem smooth_descend {G : Type} [TopologicalSpace G] [Space G] (u : DiskBundle → G)
    (hu : Smooth ⊤ (u ∘ coverProjection)) : Smooth ⊤ u := by
  intro x
  obtain ⟨f, hf, hf'⟩ := localLift x
  simpa [Function.comp_assoc, hf'] using hu.comp_smoothAt hf

theorem smooth_deckA : Smooth ⊤ deckA :=
  smooth_fst.prodMk ((smooth_snd.fst.add smooth_const).prodMk smooth_snd.snd)

theorem smooth_deckB : Smooth ⊤ deckB :=
  smooth_fst.prodMk (smooth_snd.fst.prodMk (smooth_snd.snd.add smooth_const))

theorem smooth_uncurry_ray (u : Disk) : Smooth ⊤ (Function.uncurry (ray u)) := by
  have hr : Smooth ⊤ (fun z : UniversalCover × ℝ => ramp z.2) :=
    smooth_snd.post_cd _ (by unfold ramp; fun_prop)
  have hs : Smooth ⊤ (fun z : UniversalCover × ℝ => slide u z.1.1 z.2) := by
    apply smooth_subtype_iff.mpr
    simp only [slide]
    exact ((smooth_const.sub hr).smul_const _).add (hr.smul (smooth_subtype_val.comp smooth_fst.fst))
  exact hs.prodMk ((smooth_snd.mul smooth_fst.snd.fst).prodMk (smooth_snd.mul smooth_fst.snd.snd))

theorem smooth_ray (u : Disk) (x : UniversalCover) : Smooth ⊤ (ray u x) := by
  show Smooth ⊤ ((Function.uncurry (ray u)) ∘ fun t => (x, t))
  exact (smooth_uncurry_ray u).comp (smooth_const.prodMk smooth_id)

theorem smooth_toZero (y : Tor3) :
    ∃ γ : ℝ → Tor3, Smooth ⊤ γ ∧ γ 0 = 0 ∧ γ 1 = y := by
  refine ⟨fun t i => ((t * circleLog (y i) : ℝ) : UnitAddCircle), ?_, ?_, ?_⟩
  · exact smooth_pi.mpr fun _ => smooth_coe_circle.comp (smooth_id.mul smooth_const)
  · funext i; simp
  · funext i; simp

/-- Suppose f intertwines path transports A and B upstairs.
If conjugation by its base value takes A to B around each of
the two standard loops downstairs, f descends. -/
theorem descend_of_monodromy {G : Type} [Group G]
    (A B : (ℝ → DiskBundle) → G) (u : Disk) (k : G)
    (hA : k * A (pathA u) * k⁻¹ = B (pathA u))
    (hB : k * A (pathB u) * k⁻¹ = B (pathB u))
    (f : UniversalCover → G) (hbase : f (base u) = k)
    (hpath : ∀ γ, Smooth ⊤ γ →
      B (coverProjection ∘ γ) = f (γ 1) * A (coverProjection ∘ γ) * (f (γ 0))⁻¹) :
    ∃ g : DiskBundle → G, g ∘ coverProjection = f := by
  have period (d : UniversalCover → UniversalCover) (dd : coverProjection ∘ d = coverProjection) (sd : Smooth ⊤ d)
      (hg :
        let p := coverProjection ∘ ray u (d (base u))
        k * A p * k⁻¹ = B p) : f ∘ d = f := by
    -- Intertwining for the ray to d(base) forces f(d(base)) = f(base).
    have db : f (d (base u)) = k := by
      dsimp only at hg
      rw [hpath _ (smooth_ray _ _), ray_one, ray_zero, hbase] at hg
      exact (mul_right_cancel (mul_right_cancel hg)).symm
    funext x
    -- Now f(d(x)) = f(x), comparing ray and d-translate.
    have hx := hpath (d ∘ ray u x) (sd.comp (smooth_ray u x))
    rw [← Function.comp_assoc, dd, hpath _ (smooth_ray u x),
      Function.comp_apply, Function.comp_apply, ray_one, ray_zero, db, hbase] at hx
    exact (mul_right_cancel (mul_right_cancel hx)).symm
  exact descend f (period _ coverProjection_deckA smooth_deckA hA) (period _ coverProjection_deckB smooth_deckB hB)

end Yamabe.TorusCap.DiskBundle.SpinBundle

end

end

end OAI
