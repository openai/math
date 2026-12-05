module

public import OAI.Yamabe.Monopole.AlmostKahlerAdaptedDef
public import OAI.Yamabe.Monopole.AlmostKahlerValidMetric
public import OAI.Yamabe.Monopole.SpinAxes
import OAI.Yamabe.Monopole.AlmostKahlerFrameBasic
import OAI.Yamabe.Manifolds.Solder.SolderRotations
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-! Realizing presentations by bundle frames. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds
open Filter Topology
open scoped Yamabe.NormedInstances

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}
variable {P : Bundle X SO4}

section Static
variable {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E} {e : Solder X E4} {α : Form X ℝ 1}
    {θ : Solder X E4}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
private theorem compare_frame (he : (e x).IsInvertible) (hθ : (θ x).IsInvertible)
    (hm : θ.metric x = e.metric x) (ho : θ.orient x = e.orient x) :
    inFrame (θ x) (e.compare θ x) = e x := by
  have h : SO4.mat (e.compare θ x) ∘L e x = θ x :=
    e.rotate_compare θ he hθ hm.symm ho.symm
  simpa only [h, mul_one, inFrame_one] using inFrame_rotate (e x) (e.compare θ x) 1

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Presents.adapted (h : Presents o g a e α x)
    {L : E →L[ℝ] E4} {r : SO4} (hr : inFrame L r = e x) :
    Adapted (a x) L r := (h.now.regular_adapted hr).2

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem Valid.regular (h : Valid θ.orient θ.metric a x) (hθ : (θ x).IsInvertible) :
    Regular (a x) (θ x) := by
  obtain ⟨e, α, h⟩ := h
  exact (h.now.regular_adapted (compare_frame h.inv hθ h.metric h.orient)).1

omit [FiniteDimensional ℝ E] in
theorem Presents.frame (h : Presents θ.orient θ.metric a e α x)
    (_hP : P.RegularAt ⊤ x) (hθ : P.SmoothSolderAt ⊤ θ x) :
    ∃ r : X → SO4, P.SmoothFrameAt ⊤ r x ∧
      ∀ᶠ y in 𝓝 x, inFrame (θ y) (r y) = e y := by
  refine ⟨e.compare θ, ?_, ?_⟩
  · exact (h.goodA.smoothBundleMapAt_compare (P := 1) hθ
      (h.eventually.mono fun _ hy => hy.metric.symm)
      (h.eventually.mono fun _ hy => hy.orient.symm)).smoothFrameAt
  · have hi : ∀ᶠ y in 𝓝 x, (θ y).IsInvertible := by simpa using hθ.2
    filter_upwards [h.eventually, hi] with y hy hi
    exact compare_frame hy.inv hi hy.metric hy.orient

end Static

variable {S : Type} [TopologicalSpace S] [Space S] {s : S}
variable {o : Orientation X} {a : S → X → TwistedAlmostKahler E}
    {e : S → Solder X E4} {α : S → Form X ℝ 1}
    {θ : S → Solder X E4}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FramePresentation.frame (h : FramePresentation o (fun t => (θ t).metric) a e α s x)
    (ho : ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2)
    (_hP : P.RegularAt ⊤ x) (hθ : P.SolderFamilyAt ⊤ θ s x) :
    ∃ r : S × X → SO4, (P.pull Prod.snd).SmoothFrameAt ⊤ r (s, x) ∧
      ∀ᶠ z in 𝓝 (s, x), inFrame (θ z.1 z.2) (r z) = e z.1 z.2 := by
  refine ⟨_, h.goodFamA.smoothFrameAt_compare hθ
    (h.local_match.mono fun _ hz => hz.metric.symm)
    ((h.local_match.and ho).mono fun _ hz => hz.1.orient.symm.trans hz.2), ?_⟩
  have hi : ∀ᶠ z in 𝓝 (s, x), (θ z.1 z.2).IsInvertible := by simpa using hθ.2
  filter_upwards [h.local_match, hi, ho] with z hz hi ho
  exact compare_frame hz.inv hi hz.metric (ho.symm.trans hz.orient)

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI
