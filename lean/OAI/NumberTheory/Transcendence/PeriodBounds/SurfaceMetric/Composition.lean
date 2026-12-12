module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity

/-! Elementary operations on approximations on a Roof. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped ENNReal NNReal

open SurfaceEnergy

namespace Roof.Approx

variable {S U : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U] [ChartedSpace ℂ U]
  {p : U → S} {g : ConformalMetric S} {r : Roof p}

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {f : U → X} {F : ℕ → r.cap.X → X}

theorem pair [IsSurface S] (ha : r.Approx g f F)
    {h : U → Y} {H : ℕ → r.cap.X → Y} (hb : r.Approx g h H) :
    r.Approx g (fun x => (f x, h x)) (fun n x => (F n x, H n x)) where
  lip n := (ha.lip n).pairWith (hb.lip n)
  eq K hc := by
    filter_upwards [ha.eq K hc, hb.eq K hc] with n hf hh
    intro x hx
    rw [hf x hx, hh x hx]
  span := by
    have := r.b_reg.base_connected
    obtain ⟨d,hd⟩ := ha.span
    obtain ⟨e,he⟩ := hb.span
    obtain ⟨u,hu⟩ := d.exists_add e g
    exact ⟨u, fun n => ((hd n).mono (fun x =>
      (le_add_of_nonneg_right (e.bound_pos g x).le).trans (hu x))).pair
      ((he n).mono (fun x =>
        (le_add_of_nonneg_left (d.bound_pos g x).le).trans (hu x)))⟩

theorem postOn (ha : r.Approx g f F)
    {K : Set X} {C : ℝ≥0} {m : X → Y} (hm : LipschitzOnWith C m K)
    (h : ∀ n x, F n x ∈ K) :
    r.Approx g (m ∘ f) (fun n => m ∘ F n) where
  lip n := by
    intro t x hx
    obtain ⟨L,b,hb,hL⟩ := ha.lip n t hx
    exact ⟨_,b,hb, hm.comp hL (fun _ _ => h ..)⟩
  eq k hc := by
    filter_upwards [ha.eq k hc] with n hn
    exact fun x hx => congrArg m (hn x hx)
  span := by
    obtain ⟨d,hd⟩ := ha.span
    let D : ℝ := max C 1
    let e : Depth S := {d with C := D * d.C, pos := mul_pos (by unfold D; positivity) d.pos}
    refine ⟨e, fun n x => ConformalMetric.BondDomination.mono (K := C * d.bound g (p x)) ?_ ?_⟩
    · refine Tilt.trans ?_ (hd n x).tilt C.coe_nonneg
      exact Tilt.of_le (Eventually.of_forall fun _ =>
        hm.dist_le_mul _ (h ..) _ (h ..)) (fun _ => dist_nonneg)
    · have e' : e.bound g (p x) = D * d.bound g (p x) := mul_assoc ..
      rw [e']
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (d.bound_pos g _).le

theorem post (ha : r.Approx g f F)
    {C : ℝ≥0} {m : X → Y} (hm : LipschitzWith C m) :
    r.Approx g (m ∘ f) (fun n => m ∘ F n) :=
  ha.postOn (K := univ) hm.lipschitzOnWith (fun _ _ => trivial)

end Roof.Approx

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
