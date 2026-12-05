module

public import OAI.Yamabe.Continuation.ProbeRecursion
public import OAI.Yamabe.Manifolds.SmoothBumps
import OAI.Yamabe.Continuation.EquivariantExtension
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-!
# Realizing prescribed pointwise values

Use the equivariant extension lemma of `Haar` fiberwise in a rotation
bundle frame and insert a cutoff.
-/

namespace Yamabe.Continuation.ResolventProbe
open Manifolds Monopole Topology Filter Set
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {X : Type} [TopologicalSpace X] [Space X] [HasSmoothBumps ⊤ X] {P : Bundle X SO4}

/-- Produce an Prescription on X taking any prescribed stabilizer-invariant value
at a prescribed input outside a closed invariant set. It vanishes on that
set. Also both input and output are bounded by one constant on support. -/
private theorem realize
    {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ρ : SpinGaugeGroup →G (V ≃L[ℝ] V)) (σ : SpinGaugeGroup →G (W ≃L[ℝ] W))
    (hP : P.Regular ⊤) (x : X)
    {s : Set V} (hs : IsClosed s) (hstable : ∀ g, MapsTo (ρ g) s s)
    {v : V} (hv : v ∉ s) {w : W}
    (hw : ∀ g : GaugeGroup, ρ (SpinGaugeGroup.gauge g) v = v → σ (SpinGaugeGroup.gauge g) w = w) :
    ∃ f : X → V → W, Prescription.SmoothEquivariantOn P ρ σ f univ ∧ f x v = w ∧
      (∀ y z, z ∈ s → f y z = 0) ∧
      (∃ C : ℝ, ∀ y z, f y z ≠ 0 → ‖z‖ ≤ C ∧ ‖f y z‖ ≤ C) := by
  have cr : Continuous fun g => (ρ g : V →L[ℝ] V) := continuous_cle_coe.comp ρ.continuous
  have cs : Continuous fun g => (σ g : W →L[ℝ] W) := continuous_cle_coe.comp σ.continuous
  obtain ⟨h, dh, kh, eh, sh, he⟩ := exists_smooth_equivariant
    (ρ.comp SpinGaugeGroup.gauge).toMonoidHom (σ.comp SpinGaugeGroup.gauge).toMonoidHom
    (cr.comp SpinGaugeGroup.gauge.continuous) (cs.comp SpinGaugeGroup.gauge.continuous)
    hs (fun g => hstable _) hv hw
  have eh' : Prescription.GaugeEquivariant ρ σ h := eh
  -- h constant in frame P.frame x, hence smooth near x.
  let f₀ (y : X) := Prescription.rotate ρ σ (P.frame x y) h
  let B := P.push SpinGaugeGroup.split
  have ok : (B.push ρ).SmoothFiberMapAt (B.push σ) ⊤ f₀ x :=
    Bundle.smoothFiberMapWithin_of_inFrames_const (Smooth.of_contDiff dh) (fun y z => by
      simp only [f₀, Prescription.rotate, B, Bundle.frame_push, ContinuousLinearEquiv.symm_apply_apply])
  have hB : B.Regular ⊤ := hP.push _
  have ev := ok.eventually ((hB.push _) x) ((hB.push _) x)
  obtain ⟨b, db, sb, bx, rb⟩ := HasSmoothBumps.bump (n := ⊤) ev
  refine ⟨fun y => b y • f₀ y, ⟨fun y _ => (eh'.rotate _).smul _, ?_⟩, ?_, ?_, ?_⟩
  · intro y _
    by_cases hy : y ∈ tsupport b
    · have oky : (B.push ρ).SmoothFiberMapAt (B.push σ) ⊤ f₀ y := sb hy
      exact Bundle.SmoothFiberMapWithin.smul_left oky (db y)
    · apply Bundle.SmoothFiberMapWithin.congr_of_eventuallyEq_insert Bundle.smoothFiberMapWithin_zero
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isClosed_tsupport b).isOpen_compl.mem_nhds hy)]
        with t ht
      simp only [image_eq_zero_of_notMem_tsupport ht, zero_smul]
      rfl
  · simp only [bx.self_of_nhds, one_smul, f₀, hP.self, Prescription.rotate_one, he]
  · intro y z hz
    have hz' : (ρ (SpinGaugeGroup.split (P.frame x y))).symm z ∈ s := by
      simpa only [map_inv] using! hstable (SpinGaugeGroup.split (P.frame x y))⁻¹ hz
    simp only [Pi.smul_apply, f₀, Prescription.rotate, sh _ hz', map_zero, smul_zero]
  · have H : Continuous fun p : ℝ × SpinGaugeGroup × V =>
        (ρ p.2.1 p.2.2, p.1 • σ p.2.1 (h p.2.2)) :=
      ((cr.comp continuous_snd.fst).clm_apply continuous_snd.snd).prodMk
        (continuous_fst.smul
          ((cs.comp continuous_snd.fst).clm_apply (dh.continuous.comp continuous_snd.snd)))
    have K : IsCompact (Icc (0:ℝ) 1 ×ˢ (univ : Set SpinGaugeGroup) ×ˢ tsupport h) :=
      isCompact_Icc.prod (isCompact_univ.prod kh)
    obtain ⟨C, hC⟩ := K.exists_bound_of_continuousOn H.continuousOn
    refine ⟨C, fun y z hz => ?_⟩
    let g := SpinGaugeGroup.split (P.frame x y)
    change b y • σ g (h ((ρ g).symm z)) ≠ 0 at hz
    have hsupp : (ρ g).symm z ∈ tsupport h :=
      subset_tsupport _ fun h0 => hz (by rw [h0, map_zero, smul_zero])
    have he' : ‖(ρ g ((ρ g).symm z), b y • σ g (h ((ρ g).symm z)))‖ ≤ C :=
      hC (b y, g, (ρ g).symm z) ⟨rb _, mem_univ _, hsupp⟩
    rw [ContinuousLinearEquiv.apply_symm_apply, Prod.norm_def, max_le_iff] at he'
    exact he'

/-- Any stabilizer-fixed value occurs as output of a starting prescription. -/
public theorem exists_start (hP : P.Regular ⊤) (x : X) {v : InputFiber} {w : AuxiliaryFiber}
    (hw : ∀ g : GaugeGroup, inRep (SpinGaugeGroup.gauge g) v = v → uRep (SpinGaugeGroup.gauge g) w = w) :
    ∃ f : InitialSource P, f.f x v = w := by
  obtain ⟨f, hf, he, -, C, hC⟩ := realize inRep uRep hP x isClosed_empty
    (fun _ => mapsTo_empty _ _) (notMem_empty v) hw
  refine ⟨⟨f, hf, max 0 C, fun y z => ?_⟩, he⟩
  by_cases hz : f y z = 0
  · rw [hz, norm_zero]
    exact le_max_left _ _
  · exact (hC y z hz).2.trans (le_max_right _ _)

/-- If some input probe has nonzero trilinear value, any stabilizer-fixed
output occurs for a finishing prescription. -/
public theorem exists_finish {ι : Type} [Fintype ι] (hP : P.Regular ⊤) (x : X)
    {v : Spinor × ProbeTuple ι} {w : EquationFiber} (hv : ∃ i, AuxiliaryFiber.tri (v.2 i) ≠ 0)
    (hw : ∀ g : GaugeGroup, finishRep ι (SpinGaugeGroup.gauge g) v = v → outRep (SpinGaugeGroup.gauge g) w = w) :
    ∃ f : OutputFunction P ι, f.f x v = w := by
  obtain ⟨i, hi⟩ := hv
  let s : Set (Spinor × ProbeTuple ι) := {z | AuxiliaryFiber.tri (z.2 i) = 0}
  have hs : IsClosed s := isClosed_eq
    (AuxiliaryFiber.tri.continuous.comp (show Continuous (fun z : Spinor × ProbeTuple ι => z.2 i) by
      simpa only [Function.comp_def, ProbeTuple.proj_apply] using
        (ProbeTuple.proj i).continuous.comp (continuous_snd (X := Spinor))))
    continuous_const
  have hstable (g) : MapsTo (finishRep ι g) s s := by
    intro z (hz : AuxiliaryFiber.tri (z.2 i) = 0)
    change AuxiliaryFiber.tri ((finishRep ι g z).2 i) = 0
    rw [AuxiliaryFiber.tri_apply] at hz
    simp only [finishRep_apply, manyRep_apply, AuxiliaryFiber.tri_apply, pos_uRep, SpinGaugeGroup.tri_pos, hz, map_zero]
  obtain ⟨f, hf, he, hvanish, C, hC⟩ := realize (finishRep ι) outRep hP x hs hstable hi hw
  refine ⟨⟨f, hf, fun y z hz => hvanish y z (hz i), C, fun y z hz => ?_⟩, he⟩
  by_contra hne
  exact hz.not_ge ((show ‖z.1‖ ≤ ‖z‖ from le_max_left _ _).trans (hC y z hne).1)

end Yamabe.Continuation.ResolventProbe

end OAI
