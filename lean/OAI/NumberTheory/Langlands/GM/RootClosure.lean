module

public import OAI.NumberTheory.Langlands.GM.RootDescent
import OAI.NumberTheory.Langlands.GM.RootLift
import OAI.NumberTheory.Langlands.GM.ShapeBridge

/-!
# Root descent theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

theorem rootDescent : RootDescent := by
  intro n _ _ G B pl royal hb hg
  have c : Crown G := ⟨pl,royal⟩
  obtain ⟨F,hf,hbf,A,meet,fin,over⟩ := meets_number c hb hg
  obtain ⟨E,he,hfe,hm⟩ : ∃ E, NF E ∧ F ≤ E ∧ ∀ W : FRep ℂ G, W.Algebraic → Model E W := by
    refine pl.model hf (hg.mono hbf) (meet.le_crest.trans crest_le) fin over ?_
    intro J _ _ s S hs ne
    change s.Stable G S at hs
    obtain ⟨w,v,vS,v0,hv⟩ := hs.exists_flame pl.hasCut ne
    let L := A ⊓ stabil w
    have hl : s.Stable L (s.embers w) := Shape.embers_stable w inf_le_right
    refine ⟨s.embers w, L, inf_le_left, ⟨v,vS,hv,v0⟩,
      stable_embers pl.hasCut (hg.mono hbf) s w, hl, ?_, ?_⟩
    · exact fun f ef x hx => Shape.Flame.end_mem hx pl.hasCut f ef
    intro x hx y hy hyx
    let U := s.span L {x}
    have le : U ≤ s.embers w := hl.span_le (Set.singleton_subset_iff.mpr hx)
    have he := Shape.embers_span c meet le (s.stable_span L {x})
    have uy : y ∈ U := by
      refine he ⟨Submodule.span_mono ?_ hyx, hy⟩
      rintro _ ⟨g,hg',rfl⟩
      exact ⟨g,hg',x,s.mem_span L rfl,rfl⟩
    refine Submodule.span_mono ?_ uy
    rintro _ ⟨g,hg',_,rfl,rfl⟩
    exact ⟨g,hg',rfl⟩
  refine ⟨E,he,hbf.trans hfe,hm,fun _ hed =>
    lift_over c (hg.mono (hbf.trans (hfe.trans hed))) (fun W h => (hm W h).mono hed)
      meet fin (fun a ha => (over a ha).mono (hfe.trans hed))⟩
