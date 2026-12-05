module
public import OAI.Yamabe.Manifolds.SmoothGroupHom.CoveringHom
public import OAI.Yamabe.Manifolds.Lie.Basic
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.Smooth.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.OpenSubgroup

namespace OAI

public section
namespace Yamabe.Manifolds

open Topology Filter
open scoped unitInterval

variable {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [PreconnectedSpace G]

lemma Lie.connected_smooth_path (g : G) :
    ∃ f : ℝ → G, Smooth ⊤ f ∧ f 0 = 1 ∧ f 1 = g := by
  let s : Subgroup G :=
    { carrier := {x | ∃ f : ℝ → G, Smooth ⊤ f ∧ f 0 = 1 ∧ f 1 = x}
      one_mem' := ⟨_, smooth_const, rfl, rfl⟩
      mul_mem' := by
        rintro x y ⟨f, sf, f0, rfl⟩ ⟨h, sh, h0, rfl⟩
        exact ⟨_, sf.gmul sh, by simp [f0,h0], rfl⟩
      inv_mem' := by
        rintro x ⟨f, sf, f0, rfl⟩
        exact ⟨_, sf.ginv, by simp [f0], rfl⟩ }
  have op : IsOpen (s : Set G) := by
    apply s.isOpen_of_mem_nhds (g := 1)
    filter_upwards [Lie.exp_log_ee G] with x hx
    exact ⟨fun t => Lie.exp G (t • Lie.log G x),
      (Lie.smooth_exp G).comp (smooth_id.smul_const _), by simp, by simpa using hx⟩
  have cl : IsClopen (s : Set G) := ⟨s.isClosed_of_isOpen op, op⟩
  change g ∈ (s : Set G)
  exact (cl.eq_univ ⟨1, s.one_mem⟩).symm ▸ Set.mem_univ g

variable {H : Type*} [Group H] [TopologicalSpace H] [Space H] [SmoothGroup H]
  {p : G →G H} (hp : p.IsCover)
include hp

lemma SmoothGroupHom.IsCover.wind_loop {g : G} (e : p g = 1) :
    ∃ f : UnitAddCircle → H, Smooth ⊤ f ∧ f 0 = 1 ∧ Winding.liftedEndpoint p (fun t => f (t : ℝ)) = g := by
  obtain ⟨h, sh, h₀, h₁⟩ := Lie.connected_smooth_path g
  let k (z : ℝ) := h (Real.smoothTransition (2*z + 1/2))
  have sk : Smooth ⊤ k := sh.comp ((Smooth.of_contDiff Real.smoothTransition.contDiff).comp
    ((smooth_const.mul smooth_id).add smooth_const))
  have l {z} (hz : z ≤ -(1/4)) : k z = 1 := by
    unfold k; rw [Real.smoothTransition.zero_of_nonpos (by linarith), h₀]
  have r {z} (hz : 1/4 ≤ z) : k z = g := by
    unfold k; rw [Real.smoothTransition.one_of_one_le (by linarith), h₁]
  let c : UnitAddCircle := ((1/2 : ℝ) : UnitAddCircle)
  let f (x) := p (k (circleLog (x - c)))
  have vanish {x} (hx : 1/4 ≤ ‖x - c‖) : f x = 1 := by
    rw [← abs_circleLog] at hx
    rcases le_abs.mp hx with h|h
    · unfold f; rw [r h, e]
    · unfold f; rw [l (by linarith), map_one]
  have sf : Smooth ⊤ f := by
    intro x
    by_cases hx : ‖x - c‖ < 1/2
    · have sa : SmoothAt ⊤ (fun y => circleLog (y-c)) x := by
        simpa only [← coord_circle] using (show SmoothAt ⊤ (coord c) x from smoothWithin_coord_circle hx)
      exact p.smooth.comp_smoothAt (sk.comp_smoothAt sa)
    · have ha : ContinuousAt (fun y => ‖y - c‖) x := by fun_prop
      refine (show SmoothAt ⊤ (fun _ => (1:H)) x from smoothAt_const).congr_of_eventuallyEq ?_
      filter_upwards [ha.eventually (le_mem_nhds (show 1/4 < ‖x-c‖ by linarith))]
        with y hy using vanish hy
  let v (t : I) := k ((t : ℝ) - 1/2)
  have cv : Continuous v := sk.continuous.comp (continuous_subtype_val.sub continuous_const)
  have w (t : I) : p (v t) = f (t : ℝ) := by
    have bd : |(t : ℝ) - 1/2| ≤ 1/2 :=
      abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    rcases bd.lt_or_eq with ht|ht
    · unfold f c v; rw [← AddCircle.coe_sub, circleLog_coe ht]
    rw [vanish]
    · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp ht with h|h
      · unfold v; rw [r (by linarith), e]
      · unfold v; rw [l (by linarith), map_one]
    · unfold c
      rw [← AddCircle.coe_sub,
        (AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) (x := (t:ℝ) - 1/2) one_ne_zero).mpr (by simpa using bd), ht]
      norm_num
  have vl : v 0 = 1 := l (by norm_num)
  have vr : v 1 = g := r (by norm_num)
  refine ⟨f, sf, by simpa [vl] using (w 0).symm, ?_⟩
  exact (hp.cover.wind_of_lift cv w).trans (by rw [vl, vr]; simp)

lemma SmoothGroupHom.IsCover.wind_pair {a b : G} (ha : p a = 1) (hb : p b = 1) :
    ∃ f : UnitAddCircle × UnitAddCircle → H, Smooth ⊤ f ∧
      Winding.liftedEndpoint p (fun t => f ((t : ℝ), 0)) = a ∧
      Winding.liftedEndpoint p (fun t => f (0, (t : ℝ))) = b := by
  obtain ⟨f,sf,f0,hf⟩ := hp.wind_loop ha
  obtain ⟨g,sg,g0,hg⟩ := hp.wind_loop hb
  exact ⟨fun x => f x.1 * g x.2, (sf.comp smooth_fst).gmul (sg.comp smooth_snd),
    by simpa [g0], by simpa [f0]⟩

end Yamabe.Manifolds

end

end OAI
