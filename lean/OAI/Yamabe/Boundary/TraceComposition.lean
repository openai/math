module

public import OAI.Yamabe.Boundary.TraceBasic
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Boundary.TorusJetTrace
import OAI.Yamabe.Boundary.JointJetExtension
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Sobolev.MixedBasic
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Sobolev.LocalModes
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

/-!
# Smooth composition in the trace space

A family of boundary functions is a trace-space plot if and only if it
extends over the seam of the four-torus as a mixed-Sobolev family one
half order higher. Use a bounded linear lift to extend; conversely,
globalize near the seam then take the bounded linear trace.
-/

namespace Yamabe.Boundary.TraceRegularity

open Filter Set Topology
open TorusJet Manifolds Sobolev

local notation "T" => UnitAddTorus (Fin 3)
local notation "D" => UnitAddTorus (Fin 4)

private abbrev tail (x : D) : T := fun i => x i.succ

private lemma smooth_tail {n : ℕ∞} : Smooth n tail := smooth_pi.mpr fun _ => smooth_apply _

private lemma compact_seam : IsCompact (range (prependNormal 0 : T → D)) := by
  apply isCompact_range
  refine continuous_pi fun i => ?_
  induction i using Fin.cases <;> simp [prependNormal]
  · exact continuous_const
  · exact continuous_apply _

variable {P E F : Type} [TopologicalSpace P] [Space P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} [HighOrder m] {n : ℕ∞} {f : P → T → E} {s : Set P} {p : P}

public theorem prodMk (hf : TraceFamilyWithin n m f s p) {g : P → T → F}
    (hg : TraceFamilyWithin n m g s p) :
    TraceFamilyWithin n m (fun q x => (f q x, g q x)) s p := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun q => Trace.prodL (a q, b q), ?_, ?_⟩
  · exact (Smooth.of_contDiff Trace.prodL.contDiff).comp_smoothWithin (ha.prodMk hb)
  · filter_upwards [hfa, hgb] with q hfa hgb
    funext x
    rw [Trace.eval_prodL, hfa, hgb]

omit [HighOrder m] [FiniteDimensional ℝ E] in
public theorem traceFamilyWithin {u : T → E} (hu : IsTrace m u) : TraceFamilyWithin n m
    (fun _ => u) s p := by
  obtain ⟨a, rfl⟩ := hu
  exact traceFamilyWithin_eval smoothWithin_const

public theorem isTrace_prodMk {u : T → E} {v : T → F}
    (hu : IsTrace m u) (hv : IsTrace m v) : IsTrace m (fun x => (u x, v x)) :=
  (prodMk (n := 0) (s := univ) (p := (0 : ℝ)) (traceFamilyWithin hu) (traceFamilyWithin hv)).isTrace

private lemma traceFamilyWithin_iff_lift :
    TraceFamilyWithin n m f s p ↔ ∃ a : P → Bulk m E, SmoothWithin n a s p ∧
      ∀ᶠ q in 𝓝[insert p s] p, ∀ x, (a q).eval (prependNormal 0 x) = f q x := by
  have hm : 3 ≤ m := le_trans (by decide) (high_order m)
  have hi : 0 < m := lt_of_lt_of_le (by decide) hm
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨L, hL, _⟩ := hasJointExtension E m 0 hi
    refine ⟨fun q => L (b q), (Smooth.of_contDiff L.contDiff).comp_smoothWithin hb, ?_⟩
    filter_upwards [he] with q hq
    have hid : traceL m 0 (L (b q)) = b q := Modes.ext (by rw [coef_traceL hi, hL _ _ hi, ite_eq_left rfl])
    intro x
    rw [← eval_traceL_zero hm, hid, hq]
  · rintro ⟨a, ha, he⟩
    refine ⟨fun q => traceL m 0 (a q), (Smooth.of_contDiff (traceL m 0).contDiff).comp_smoothWithin ha, ?_⟩
    filter_upwards [he] with q hq
    funext x
    rw [eval_traceL_zero hm, hq]

private lemma id_good (x : D) : Function.Bijective (diff (id : D → D) x) := by
  rw [diff_id]
  exact Function.bijective_id

private lemma traceFamilyWithin_iff_mix :
    TraceFamilyWithin n m f s p ↔ ∃ h : P → D → E, (∀ x, MixedRegularityWithin n m h s p (prependNormal 0 x)) ∧
      ∀ᶠ q in 𝓝[insert p s] p, ∀ x, h q (prependNormal 0 x) = f q x := by
  rw [traceFamilyWithin_iff_lift]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨_, fun x => MixedRegularityWithin.of_eval smoothAt_id (id_good _).surjective ha, he⟩
  · rintro ⟨h, hm, he⟩
    obtain ⟨a, ha, he'⟩ := exists_modes_of_mixedRegularityWithin (c := id) (F := h) (by simp)
      compact_seam (fun y _ => ⟨smoothAt_id, id_good y⟩)
      (injOn_id _) (by rintro _ ⟨x, rfl⟩; exact hm x)
    refine ⟨a, ha, ?_⟩
    have hu : ∀ᶠ z in 𝓝[insert p s] p ×ˢ 𝓝ˢ (range (prependNormal 0 : T → D)),
        (a z.1).eval z.2 = h z.1 z.2 :=
      compact_seam.mem_prod_nhdsSet_of_forall he'
    filter_upwards [hu.curry, he] with q hq he
    intro x
    exact Eq.trans (subset_of_mem_nhdsSet hq ⟨x, rfl⟩) (he x)

public theorem postW (hf : TraceFamilyWithin n m f s p) {g : P × T × E → F}
    (hg : ∀ x, SmoothWithin (n + m) g (insert p s ×ˢ univ) (p, x, f p x)) :
    TraceFamilyWithin n m (fun q x => g (q, x, f q x)) s p := by
  obtain ⟨h, hm, he⟩ := traceFamilyWithin_iff_mix.mp hf
  have ht (x : T) : tail (prependNormal 0 x) = x := by ext; simp [tail, prependNormal]
  refine traceFamilyWithin_iff_mix.mpr ⟨fun q y => g (q, tail y, h q y), ?_, ?_⟩
  · intro x
    have hu : SmoothWithin (n + m) g (insert p s ×ˢ univ) (p, tail (prependNormal 0 x), h p (prependNormal 0 x)) := by
      rw [he.self_of_nhdsWithin (mem_insert ..), ht]
      exact hg x
    exact ((MixedRegularityWithin.param smoothWithin_id).prodMk ((MixedRegularityWithin.space smooth_tail.smoothAt).prodMk (hm x))).postW hu
      (by filter_upwards [self_mem_nhdsWithin] with z hz using ⟨hz.1, trivial⟩)
  · filter_upwards [he] with q hq
    intro x
    rw [ht, hq]

public theorem post (hf : TraceFamilyWithin n m f s p) {g : P × T × E → F}
    (hg : ∀ x, SmoothAt ⊤ g (p, x, f p x)) :
    TraceFamilyWithin n m (fun q x => g (q, x, f q x)) s p :=
  postW (g := g) hf (fun x => ((hg x).of_le le_top).smoothWithin)

public theorem of_joint
    (hf : ∀ x, SmoothWithin (n + m) (Function.uncurry f) (insert p s ×ˢ univ) (p, x)) :
    TraceFamilyWithin n m f s p := by
  let a := (0 : Trace m E)
  refine postW (g := fun z : P × T × E => f z.1 z.2.1) (traceFamilyWithin a.isTrace_eval) ?_
  intro x
  exact (hf x).comp_of_eq (smoothWithin_fst.prodMk smoothWithin_snd.fst) (fun _ hz => ⟨hz.1, trivial⟩) rfl

public theorem isTrace_post {u : T → E} (hu : IsTrace m u) {g : T × E → F}
    (hg : ∀ x, SmoothAt ⊤ g (x, u x)) :
    IsTrace m (fun x => g (x, u x)) :=
  (post (n := 0) (s := univ) (p := (0 : ℝ)) (g := g ∘ Prod.snd)
    (traceFamilyWithin hu) (fun x => (hg x).comp_of_eq smoothAt_snd rfl)).isTrace

public theorem isTrace_of_smooth {u : T → E} (hu : Smooth ⊤ u) : IsTrace m u :=
  (of_joint (n := 0) (f := fun _ => u) (s := univ) (p := (0 : ℝ))
    (fun _ => ((hu.comp smooth_snd).of_le le_top).smoothWithin)).isTrace

end Yamabe.Boundary.TraceRegularity

end OAI

namespace OAI

/-! # Smooth composition in the trace space -/

public section

namespace Yamabe.Boundary

open Filter Set Topology
open Yamabe.Sobolev Yamabe.Manifolds

local notation "T" => UnitAddTorus (Fin 3)

variable {P E F : Type} [TopologicalSpace P] [Space P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {n : ℕ∞} {f : P → T → E} {g : P → T → F} {s : Set P} {p : P}

variable [HighOrder m]

theorem TraceFamilyWithin.prodMk (hf : TraceFamilyWithin n m f s p)
    (hg : TraceFamilyWithin n m g s p) :
    TraceFamilyWithin n m (fun q x => (f q x, g q x)) s p :=
  TraceRegularity.prodMk hf hg

omit [HighOrder m] [FiniteDimensional ℝ E] in
theorem IsTrace.traceFamilyWithin {u : T → E} (hu : IsTrace m u) : TraceFamilyWithin n m
    (fun _ => u) s p :=
  TraceRegularity.traceFamilyWithin hu

theorem TraceFamilyWithin.postW (hf : TraceFamilyWithin n m f s p) {g : P × T × E → F}
    (hg : ∀ x, SmoothWithin (n + m) g (insert p s ×ˢ univ) (p, x, f p x)) :
    TraceFamilyWithin n m (fun q x => g (q, x, f q x)) s p :=
  TraceRegularity.postW hf hg

theorem TraceFamilyWithin.post (hf : TraceFamilyWithin n m f s p) {g : P × T × E → F}
    (hg : ∀ x, SmoothAt ⊤ g (p, x, f p x)) :
    TraceFamilyWithin n m (fun q x => g (q, x, f q x)) s p :=
  TraceRegularity.post hf hg

theorem TraceFamilyWithin.of_joint
    (hf : ∀ x, SmoothWithin (n + m) (Function.uncurry f) (insert p s ×ˢ univ) (p, x)) :
    TraceFamilyWithin n m f s p :=
  TraceRegularity.of_joint hf

theorem IsTrace.prodMk {u : T → E} {v : T → F} (hu : IsTrace m u) (hv : IsTrace m v) :
    IsTrace m (fun x => (u x, v x)) :=
  TraceRegularity.isTrace_prodMk hu hv

theorem IsTrace.post {u : T → E} (hu : IsTrace m u) {g : T × E → F}
    (hg : ∀ x, SmoothAt ⊤ g (x, u x)) :
    IsTrace m (fun x => g (x, u x)) :=
  TraceRegularity.isTrace_post hu hg

theorem IsTrace.of_smooth {u : T → E} (hu : Smooth ⊤ u) : IsTrace m u :=
  TraceRegularity.isTrace_of_smooth hu

end Yamabe.Boundary

end

end OAI
