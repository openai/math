module

public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
public import OAI.Yamabe.Manifolds.Bundle.TransportDependence
public import OAI.Yamabe.Manifolds.BundleTangentRegularity
public import OAI.Yamabe.Monopole.Pullback
public import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Holonomy in continuous families -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Set Filter Topology

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable {T : Type} [TopologicalSpace T] [Space T] {t : T}

variable {A : T → Connection X G}

open Bundle

theorem va_of_cFamA {x : X}
    (h : (1 : Bundle X G).ConnectionFamilyAt 0 A t x) :
    (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionAt 0 (Function.uncurry A) (t, x) := by
  simpa [ConnectionFamilyAt, ConnectionFamilyWithin, show (1 : Bundle X G).frame x = 1 from rfl] using! h

local notation "I" => Icc (0 : ℝ) 1

/-- Continuity of transport for a family of connections, on a trivial bundle.
Joint SmoothSectionAt regularity is assumed only at the limiting parameter value, over
each point of space (not just along path), with no compactness requirement.
A tube argument yields a fixed neighborhood of all nearby paths. -/
theorem continuousAt_pt [RegularModel X ⊤]
    (h : ∀ x, (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionAt 0 (Function.uncurry A) (t, x))
    {γ : T → ℝ → X} (hγ : SmoothOn 1 (Function.uncurry γ) (univ ×ˢ I)) :
    ContinuousAt (fun p => (1 : Bundle X G).parallelTransport (A p) (γ p)) t := by
  have ho : IsOpen {z | (((tangentBundle X).hom 1).pull Prod.snd).SmoothSectionAt 0 (Function.uncurry A) z} :=
    isOpen_smoothSectionAt (((regular_tangentBundle X).hom regular_one).pull smooth_snd)
  have hc : IsCompact (γ t '' I) :=
    isCompact_Icc.image_of_continuousOn
      (hγ.comp (smoothOn_const.prodMk smoothOn_id) (fun _ hx => ⟨trivial, hx⟩)).continuousOn
  obtain ⟨u,s,hu,hs,ht,him,hsub⟩ :=
    generalized_tube_lemma (s := {t}) isCompact_singleton hc ho (by
      rintro ⟨p,x⟩ ⟨rfl,_⟩
      exact h x)
  let S := u ∩ {p | MapsTo (γ p) I s}
  have hS : S ∈ 𝓝 t := by
    have e : ∀ᶠ p in 𝓝 t, ∀ a ∈ I, a ∈ I → γ p a ∈ s := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro a ha
      have ha' := him (mem_image_of_mem (γ t) ha)
      filter_upwards [eventually_nhdsWithin_iff.mp
        ((hγ.continuousOn (t,a) ⟨trivial,ha⟩).eventually (hs.eventually_mem ha'))]
        with z hz hz' using hz ⟨trivial,hz'⟩
    filter_upwards [hu.mem_nhds (ht rfl), e] with p hp hp'
      using ⟨hp, fun _ ha => hp' _ ha ha⟩
  have hf : (1 : Bundle X G).TransportFamily 0 A γ s S I := by
    refine ⟨uniqueDiffOnLeaves_of_isOpen hs, regularOn_one, ?_, ?_, fun z hz => hz.1.2 hz.2⟩
    · intro p hp x hx
      simp only [show (1 : Bundle X G).frame x = 1 from rfl, one_potentialWithin_one]
      exact SmoothSectionAt.smoothSectionWithin (hsub (a := (p,x)) ⟨hp.1,hx⟩)
    · rw [zero_add]
      exact hγ.mono (fun _ hz => ⟨trivial,hz.2⟩)
  have hsPt := smoothFrameOn_one.mp hf.smoothBundleMapOn_parallelTransport.smoothFrameOn
  exact hsPt.continuousOn.continuousAt hS

end Yamabe.Localization.Holonomy.Transport

/-! # The gauge input to holonomy -/

namespace Yamabe.Localization.Holonomy.Transport
open scoped Yamabe.NormedInstances
open Manifolds Monopole Set

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {s : Set X} {γ : ℝ → X} {k : X → SpinGaugeGroup}

theorem A_actW (z : Configuration X) :
    ((1 : Bundle X SpinGaugeGroup).actWithin 1 k z s).A =
      (1 : Bundle X AdjointGaugeGroup).gaugeWithin 1 (SpinGaugeGroup.adj ∘ k) z.A s := by
  unfold Bundle.actWithin
  rw [Bundle.adjointGaugeBundle_one]
  rfl

theorem vert_path (hγ : SmoothOn 1 γ (Icc 0 1)) (hm : MapsTo γ (Icc 0 1) s)
    (hk : (1 : Bundle X SpinGaugeGroup).GaugeOn 1 1 k s) :
    SmoothOn 1 k s ∧
      ContinuousOn (fun t => SpinGaugeGroup.vert (k (γ t))) (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, AdjointGaugeGroup.proj (SpinGaugeGroup.vert (k (γ t))) = SpinGaugeGroup.adj (k (γ t)) := by
  have hs := Bundle.smoothFrameOn_one.mp hk.smoothBundleMapOn.smoothFrameOn
  refine ⟨hs, SpinGaugeGroup.smooth_vert.continuous.comp_continuousOn
    (hs.continuousOn.comp hγ.continuousOn hm), fun t ht => ?_⟩
  rw [← SpinGaugeGroup.adj_gauge, SpinGaugeGroup.gauge_vert_of_rot_eq_one (hk.rotationBundle _ (hm ht))]

variable {T : Type} [TopologicalSpace T] [Space T] {t : T}

theorem cFam_of_xFam {c : T → Configuration X}
    (h : ∀ x, (1 : Bundle X SpinGaugeGroup).ConfigFamilyAt 0 c t x) :
    ∀ x, (1 : Bundle X AdjointGaugeGroup).ConnectionFamilyAt 0 (fun p => (c p).A) t x := by
  rw [← Bundle.adjointGaugeBundle_one]
  exact fun x => (h x).A

end Yamabe.Localization.Holonomy.Transport

end

end

end OAI
