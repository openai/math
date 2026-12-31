module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Bright
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hears
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Helium
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Focus
import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated.Tangent

/-!
# The calibration charts read all gradients of bright scripts
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open BlochKato Cal Probability.Langlands.Cov EN Vent LinearAlgebra.Langlands.MatrixTape Assay _root_.Filter TimeGroup
open scoped Topology RealInnerProductSpace

namespace Sound

open Probability.Langlands

variable {hd : d.Basic} [DecidableEq (Shape d.size)] {R : Roll K}
    {I : Type} {U : UFrame I} {k : I → ℕ} {pick : Crayon D k}
    {E : ∀ i, Engine (X.C.surface R (k i))}
    {c : Loom (X.pack hd) k (fun i => (E i).X)}
    {s : ∀ i, Script (X.C.surface R (k i)).D (Strip (D.W (k i)) (Shape d.size))}
    (ht : TangentLaw (Shape d.size))
    (hc : Calibrated (X.pack hd) U k 1 E pick c)
include ht hc

private lemma flat :
    Flat U E (fun i => (lamp (E i) m (s i) (c i)).chart) where
  metric x y := by
    simpa only [one_smul] using! hc.metric_frame ht (X.stack hd) 1 x y
  quiet x := hc.quiet (X.stack hd) (exp (-x))

variable [Hearing]
    (h : X.Sound P w m) (hm : m.Basic) (he : ∀ i, (E i).Fine)
    (hb : ∀ᶠ i in U.f, X.Bright w m (E i) (s i))
include h hm he hb

private lemma focus_lamp (v : U.Spot (fun i => kappa (X.C.G (k i))))
    (hn : ∀ᶠ z in v.f, X.lit m (X.C.blur (k z.1) z.2) ≠ 0) :
    Focus (fun i => lamp (E i) m (s i) (c i)) v := by
  have hv : Hits U (fun i => kappa (X.C.G (k i))) v.u Sigma.fst Sigma.snd :=
    fun _ h => v.le_tail h
  have hp : ∀ᶠ z in v.f, |z.2.1.toAdd| ≤ m.D := hn.mono fun _ hz => by
    have ⟨hp,hp'⟩ := (h.lit_mem hm hz).1
    exact le_of_eq_of_le (abs_of_nonneg hp) hp'
  have hy := hc.hears_rel he hv ⟨m.D, hp⟩
  have hq : ∀ᶠ z in v.f, X.Transmission w m (E z.1).X z.2 ((s z.1).rel z.2) :=
    (v.fst.eventually hb).mono fun _ hb => hb.trans _
  obtain ⟨j, g, hj, hg, hconc, hderiv⟩ := h.capture hm ht hy hq hn
  refine ⟨j, g, ?_, hg, hconc, hderiv⟩
  intro x
  apply (hj x).congr
  intro z
  unfold spend
  change _ = _ - (E z.1).rel.J (c z.1 (X.stack hd) (exp (-0))) _ _
  rw [neg_zero, Cov.exp_zero]
  rfl

theorem beamline :
    Shaped U (fun i => lamp (E i) m (s i) (c i)) (fixture m) := by
  obtain ⟨r,hr⟩ := h.bound_lit hm
  refine shaped_of_focus (C := r) ?_ (flat ht hc) ?_ ?_ (focus_lamp ht hc h hm he hb)
  · exact hb.mono fun i b => b.lamp_valid h hm (he i).toSound (c i) hr
  · intro x
    have hl := hc.weighs.metric (X.stack hd) (exp (-x)) (exp (-0))
    obtain ⟨r,hr⟩ := hl.isBoundedUnder_le
    exact ⟨r,hr⟩
  · exact Eventually.of_forall fun i => (h.measurable_lit hm (k i)).aestronglyMeasurable

end Sound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
