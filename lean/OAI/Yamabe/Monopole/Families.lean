module

public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Monopole.OrdinaryEquation
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.FamilyParameters
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Riemannian.ConnectionFamilies
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.BundleParametricSections
import OAI.Yamabe.Monopole.SpinFull
import OAI.Yamabe.Monopole.GaugeActions

namespace OAI

/-!
# Families of monopole equations
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section

namespace Yamabe.Monopole

open Yamabe.Manifolds Set Filter
open scoped Yamabe.NormedInstances Topology

namespace Equation

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [RegularModel X ⊤] [FiniteDimensional ℝ E]

variable {T : Type} [TopologicalSpace T] [Space T]
  {P : Bundle X SO4} {q r : T → Equation X} {s t : Set X}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem RegularFamilyOn.apply (hq : RegularFamilyOn P q s) (p : T)
    (_hP : P.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s) : (q p).RegularBackgroundOn P s :=
  ⟨fun x hx => (hq.solder p x hx).regularWithin,
    fun x hx => (hq.alpha p x hx).smoothConnectionWithin,
    hq.prescription.comp (φ := Prod.mk p) (smooth_const.prodMk smooth_id).smoothOn (fun _ h => h)⟩

omit [FiniteDimensional ℝ E] in
theorem RegularFamily.apply (hq : RegularFamily P q) (p : T)
    (hP : P.Regular ⊤) : (q p).RegularBackground P :=
  RegularFamilyOn.apply hq p hP.regularOn uniqueDiffOnLeaves_univ

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem RegularBackgroundOn.regularFamilyOn_aux {q : Equation X} (hq : q.RegularBackgroundOn P s)
    (_hP : P.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s) :
    RegularFamilyOn P (fun _ : T => q) s :=
  ⟨fun _ x hx => .const (hq.solder x hx),
    fun _ x hx => (hq.alpha x hx).connectionFamilyWithin,
    hq.prescription.comp smooth_snd.smoothOn (fun _ h => h)⟩

omit [FiniteDimensional ℝ E] in
theorem RegularBackground.regularFamily_aux {q : Equation X} (hq : q.RegularBackground P)
    (hP : P.Regular ⊤) : RegularFamily P (fun _ : T => q) :=
  hq.regularFamilyOn_aux hP.regularOn uniqueDiffOnLeaves_univ

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem RegularFamilyOn.comp {U : Type} [TopologicalSpace U] [Space U] {f : U → T}
    (hq : RegularFamilyOn P q s) (hf : Smooth ⊤ f)
    (_hP : P.RegularOn ⊤ s) (_hs : UniqueDiffOnLeaves s) :
    RegularFamilyOn P (fun u => q (f u)) s :=
  ⟨fun p x hx => (hq.solder (f p) x hx).comp (hf p),
    fun p x hx => (hq.alpha (f p) x hx).comp (hf p),
    hq.prescription.comp ((hf.comp smooth_fst).prodMk smooth_snd).smoothOn (fun _ h => h)⟩

omit [FiniteDimensional ℝ E] in
theorem RegularFamily.comp {U : Type} [TopologicalSpace U] [Space U] {f : U → T}
    (hq : RegularFamily P q) (hf : Smooth ⊤ f) (hP : P.Regular ⊤) :
    RegularFamily P (fun u => q (f u)) :=
  RegularFamilyOn.comp hq hf hP.regularOn uniqueDiffOnLeaves_univ

omit [FiniteDimensional ℝ E] in
theorem RegularFamilyOn.mono (hq : RegularFamilyOn P q t) (hst : s ⊆ t)
    (hP : P.RegularOn ⊤ t) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t) :
    RegularFamilyOn P q s :=
  ⟨fun p x hx => (hq.solder p x (hst hx)).mono hst,
    fun p x hx => (hq.alpha p x (hst hx)).mono hx hs ht hst ((hP x (hst hx)).of_le le_top),
    hq.prescription.mono (preimage_mono hst)⟩

omit [RegularModel X ⊤] in
theorem RegularFamilyOn.congr (hq : RegularFamilyOn P q s)
    (h : ∀ p, (r p).AgreesOn (q p) s) :
    RegularFamilyOn P r s := by
  constructor
  · intro p x hx
    have hs := hq.solder p x hx
    refine Solder.regularFamilyWithin_of_invertible
      (hs.smoothSectionWithin.congr_of_mem (fun y hy => (h y.1).theta hy) hx) ?_
    rw [(h p).theta hx]
    exact hs.regularWithin.isInvertible
  · intro p x hx
    exact (hq.alpha p x hx).congr_of_eventuallyEq hx
      (eventually_mem_nhdsWithin.mono fun y hy => (h y.1).alpha hy)
  · exact hq.prescription.congr fun y hy => (h y.1).prescription hy

theorem regularFamilyOn_of_locally_aux
    (hloc : ∀ x ∈ s, ∃ u, x ∈ u ∧ IsOpen u ∧ RegularFamilyOn P q (s ∩ u)) :
    RegularFamilyOn P q s := by
  constructor
  · intro p x hx
    obtain ⟨u, hu, ho, hq⟩ := hloc x hx
    have hs := hq.solder p x ⟨hx, hu⟩
    exact Solder.regularFamilyWithin_of_invertible
      (hs.smoothSectionWithin.mono_of_mem_nhdsWithin (Bundle.tendsto_snd_famW p
        (inter_mem_nhdsWithin _ (ho.mem_nhds hu)))) hs.regularWithin.isInvertible
  · intro p x hx
    obtain ⟨u, hu, ho, hq⟩ := hloc x hx
    have hu' : s ∩ u ∈ 𝓝[s] x := inter_mem_nhdsWithin _ (ho.mem_nhds hu)
    unfold Bundle.ConnectionFamilyWithin
    refine (Bundle.SmoothSectionWithin.mono_of_mem_nhdsWithin (hq.alpha p x ⟨hx, hu⟩)
      (Bundle.tendsto_snd_famW p hu')).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [Bundle.tendsto_snd_famW p hu'] with y hy
    have e : (s ∩ u : Set X) =ᶠ[𝓝 y.2] s := inter_eventuallyEqSet_left.mpr
      (mem_of_superset (ho.mem_nhds hy.2) fun _ hz _ => hz)
    exact Bundle.potentialWithin_congr_set e.symm
  · apply Prescription.SmoothEquivariantOn.of_locally
    rintro ⟨p, x⟩ hx
    obtain ⟨u, hu, ho, hq⟩ := hloc x hx
    exact ⟨_, Bundle.tendsto_snd_famW p (inter_mem_nhdsWithin _ (ho.mem_nhds hu)), hq.prescription⟩

theorem regularFamilyOn_ordinaryW_aux {θ : T → Solder X E4} (hP : P.RegularOn ⊤ s)
    (hθ : P.SolderFamilyOn ⊤ θ s) (hs : UniqueDiffOnLeaves s) :
    RegularFamilyOn P (fun p => ordinaryW P (θ p) s) s := by
  refine ⟨hθ, fun p x hx => ?_, ?_⟩
  · exact Solder.RegularFamilyWithin.cFam_leviCivitaWithin ⊤ (hθ p x hx) SO4.full hx hs (hP x hx)
  · exact Prescription.SmoothEquivariantOn.const SpinGaugeGroup.moment_pos (.of_contDiff Spinor.contDiff_moment)

theorem regularFamily_ordinary_aux {θ : T → Solder X E4} (hP : P.Regular ⊤)
    (hθ : P.SolderFamily ⊤ θ) :
    RegularFamily P (fun p => ordinary P (θ p)) :=
  regularFamilyOn_ordinaryW_aux hP.regularOn (fun p x _ => hθ p x) uniqueDiffOnLeaves_univ

/-! ## Continuous parameters -/

variable {I : Type} [TopologicalSpace I]

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem solder_pack {q : Param I → Equation X} {p : Param I} {x : X} :
    (P.pull Prod.snd).SmoothSolderWithin ⊤ (pack q).solderForm (Prod.snd ⁻¹' s) (p, x) ↔
      P.SolderFamilyWithin ⊤ (fun i => (q i).solderForm) s p x := by
  unfold Bundle.SmoothSolderWithin Solder.RegularWithin
  rw [tangentBundle_param]
  rfl

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
private theorem alpha_pack {q : Param I → Equation X} {p : Param I} {x : X} :
    (P.pull Prod.snd).SmoothConnectionWithin ⊤ (pack q).rotationConnection (Prod.snd ⁻¹' s) (p, x) ↔
      P.ConnectionFamilyWithin ⊤ (fun i => (q i).rotationConnection) s p x :=
  (Bundle.connectionFamilyWithin_param_iff_smoothConnectionWithin (P := P) (A := fun i => (q i).rotationConnection)).symm

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] in
theorem goodOn_pack_iff {q : Param I → Equation X} (_hP : P.RegularOn ⊤ s)
    (_hs : UniqueDiffOnLeaves s) :
    (pack q).RegularBackgroundOn (P.pull Prod.snd) (Prod.snd ⁻¹' s) ↔ RegularFamilyOn P q s := by
  constructor
  · intro h
    exact ⟨fun p x hx => solder_pack.mp (h.solder (p,x) hx),
      fun p x hx => alpha_pack.mp (h.alpha (p,x) hx),
      h.prescription⟩
  · intro h
    exact ⟨fun y hy => solder_pack.mpr (h.solder y.1 y.2 hy),
      fun y hy => alpha_pack.mpr (h.alpha y.1 y.2 hy),
      h.prescription⟩

omit [FiniteDimensional ℝ E] in
theorem regularBackground_pack_iff {q : Param I → Equation X} (hP : P.Regular ⊤) :
    (pack q).RegularBackground (P.pull Prod.snd) ↔ RegularFamily P q :=
  goodOn_pack_iff hP.regularOn uniqueDiffOnLeaves_univ

end Equation
end Yamabe.Monopole

end
end OAI
