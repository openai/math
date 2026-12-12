module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Panorama
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.IDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PanEt

/-! Applying the sampling argument. -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Curves View

variable {r : ℕ} {c : Chart r} {S : c.Scene} {n : Type} [DecidableEq n] [Fintype n]
variable {X : S.view.Pan n} [Chevalley]

private lemma joint (h : Mosaic X) (hs : SceneTest X) (hg : S.GoodGroup)
    (s : FracPol r →+* ℂ) (γ : πpath c.a (c.gener s)) (p) :
    zIdentityComponent (Mono (focus X s γ) p) = palette X Set.univ := by
  rw [focus, h.et.mono_eq p (hg.dense s γ)]
  obtain ⟨K,_,_,t,ht⟩ := Chart.dense_numberField
  have hd := c.dense_loc t ht
  refine h.envelope_eq p (hs (.refl _) _ c.rat c.ev_a.symm) hg.generate
    (h.sample_dense hd ?_) ?_
  · exact ⟨(algebraMap ℚ K).comp c.rat, by
      rw [← RingHom.comp_assoc, Subsingleton.elim (t.comp _) (algebraMap ℚ ℂ), c.ev_a]⟩
  · rintro ⟨_,δ⟩ ⟨φ,hφ⟩
    exact hue_le p (hs δ t φ hφ)


variable [StructureTheory]

private lemma finish (hc : GlobalCDK) (h : Mosaic X) (hs : SceneTest X) (hg : S.GoodGroup) :
    ∃ p, Most p ∧ ∀ s γ, Bounds (focus X s γ) (p (point s)) := by
  refine ⟨_, h.most_full hc hg.trans, fun s γ => ⟨fun p => ?_, fun p => ?_, fun hp p => ?_⟩⟩
  · rw [joint h hs hg, focus, mt_specialize]
    exact hue_le_palette trivial
  · rw [joint h hs hg]
    exact h.reductive_palette ⟨⟨_,γ⟩,trivial⟩
  · rw [joint h hs hg, focus, mt_specialize]
    exact hp ⟨_,γ⟩ (funext (c.gener_val s))


public theorem Panorama.assemblyStep (hc : GlobalCDK) : Panorama := by
  intro _ _ _ hg _ _ _ _ _ hp hs
  exact finish hc (.iSum (fun i => (hp i).elim fun _ h => .pure h)) hs hg

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
