module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import OAI.Yamabe.Boundary.CollarDerivatives
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Boundary.JetLemmas

namespace OAI

/-! Differential of the cyclic cover; slab derivatives. -/

namespace Yamabe.Boundary
open Manifolds Set Filter Topology Jet.NormalDerivatives

public theorem smooth_periodize : Smooth ⊤ periodize := by
  apply smooth_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [periodize_zero]
    exact smooth_coe_circle.comp smooth_fst
  · simp only [periodize_succ]
    exact smooth_snd.apply j

public theorem injOn_periodize :
    InjOn periodize (Ioo (-(1/2)) (1/2) ×ˢ univ) := by
  intro x hx y hy h
  apply Prod.ext
  · rw [← circleLog_coe (abs_lt.mpr hx.1), ← circleLog_coe (abs_lt.mpr hy.1)]
    rw [← periodize_zero, ← periodize_zero, h]
  · funext i
    rw [← periodize_succ, ← periodize_succ, h]

public theorem diff_periodize (z : TorusCylinder) (v : ℝ × (Fin 3 → ℝ)) :
    Manifolds.diff periodize z v = @Fin.cons 3 (fun _ => ℝ) v.1 v.2 := by
  funext i
  change ((ContinuousLinearMap.proj i).comp (Manifolds.diff periodize z)) v = _
  rw [← diff_pi_apply ((smooth_periodize.of_le le_top) z)]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [periodize_zero, Fin.cons_zero]
    change Manifolds.diff ((fun t : ℝ => (t : UnitAddCircle)) ∘ Prod.fst) z v = _
    rw [diff_comp (smooth_coe_circle _) smoothAt_fst, diff_prod1, diff_coe_circle]
    rfl
  · simp only [periodize_succ, Fin.cons_succ]
    rw [diff_pi_apply (x := z) smoothAt_snd j, diff_prod2]
    rfl

public theorem isInvertible_diff_periodize (z : TorusCylinder) :
    (Manifolds.diff periodize z).IsInvertible :=
  ⟨Fin.consEquivL ℝ (fun _ : Fin 4 => ℝ), ContinuousLinearMap.ext fun v => (diff_periodize z v).symm⟩

private theorem ud_times (s : Side) : UniqueDiffOnLeaves (times s) :=
  uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_times s)

public theorem ud_slab (s : Side) : UniqueDiffOnLeaves (slab s) :=
  (ud_times s).prod uniqueDiffOnLeaves_univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public theorem dt_eq_slice {s : Side} {f : TorusCylinder → E} {z : TorusCylinder}
    (hz : z ∈ slab s) (hf : SmoothWithin 1 f (slab s) z) (v : Fin 3 → ℝ) :
    dt s f v z = Manifolds.diff (fun y => f (z.1,y)) z.2 v := by
  rw [Manifolds.diff, diffWithin_right hz.2 uniqueDiffOnLeaves_univ hz.1 hf]
  rfl

public theorem dn_eq_derivWithin {s : Side} {f : TorusCylinder → E} {z : TorusCylinder}
    (hz : z ∈ slab s) (hf : SmoothWithin 1 f (slab s) z) :
    dn s f z = derivWithin (fun t => f (t,z.2)) (times s) z.1 := by
  rw [derivWithin, ← diffWithin_selfModel, diffWithin_left hz.1 (ud_times s) hz.2 hf]
  rfl

variable {Y V X : Type*} [TopologicalSpace Y] [Space Y]

private lemma slab_eq {t : Tube X (UnitAddTorus (Fin 3))} {z : TorusCylinder} (hz : z ∈ t.domain) :
    slab t.side =ᶠ[𝓝 z] t.domain := by
  rw [eventuallyEqSet_iff]
  have h : ∀ᶠ w in 𝓝[slab t.side] z, w ∈ t.domain := dom_mem_nhdsWithin_slab t hz
  exact (eventually_nhdsWithin_iff.mp h).mono fun w hw => ⟨hw, fun h' => dom_subset_slab t h'⟩

public theorem sw_slab_iff {t : Tube X (UnitAddTorus (Fin 3))} {f : TorusCylinder → Y}
    {z : TorusCylinder} {n} (hz : z ∈ t.domain) :
    SmoothWithin n f (slab t.side) z ↔ SmoothWithin n f t.domain z :=
  ⟨fun h => h.congr_set (slab_eq hz), fun h => h.congr_set (slab_eq hz).symm⟩

variable [Model Y V] [NormedAddCommGroup V] [NormedSpace ℝ V]

public theorem diffWithin_slab_eq {t : Tube X (UnitAddTorus (Fin 3))} (f : TorusCylinder → Y)
    {z : TorusCylinder} (hz : z ∈ t.domain) :
    diffWithin f (slab t.side) z = diffWithin f t.domain z :=
  diffWithin_congr_set _ (slab_eq hz)

public theorem Jet.diffWithin_congr {s : Side} {f g : TorusCylinder → Y} (h : f =ᶠ[Jet.nb s] g) :
    diffWithin f (slab s) =ᶠ[Jet.nb s] diffWithin g (slab s) := by
  filter_upwards [eventually_eventually_nb h, Jet.slab_mem_nb s] with z he hz
  exact Manifolds.diffWithin_congr hz he

end Yamabe.Boundary

end OAI
