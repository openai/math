module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clasp.Cameo.Steady
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Noon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parasol

/-!
# Actual-label compatibilities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Rain Filter
variable {R : Roster}

theorem actualTrio (S : Shape R) [J.HaveValid] [WetAPI R] [ColorAPI R] [Gutters R]
    [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]
    (aff : IsAffine (S.atlas ⊤))
    (echo : ∀ B, (S.arrow B).EchoLaw) (port : ∀ B, (S.arrow B).PortLaw)
    (flick : ∀ B, Flicker (R.arrow B)) :
    ActualLaw S ∧ HighNoon S ∧ FewDays S := by
  have cameo {D : Setting R} {O : Screen D S} (v : O.Valid) {B a} {q : Eon}
      (h : q.Valid (S.arrow B) a) : h.brooch.Cameo O :=
    h.brooch_bow.cameo aff (WetAPI.sp v).rainDiag
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun h => h.brooch_op,?_⟩
    intro D O v B q a h e w
    exact h.brooch.everyDay O e ((cameo v h).steady w e) h.brooch_turns w
  · intro D O v B a
    obtain ⟨q,h⟩ := (Eon.high_valid (S.arrow B) a).exists
    obtain ⟨α,k,lc,p⟩ := h.brooch_pattern (cameo v h)
    exact (profile_high lc).mono fun _ stable h =>
      h.anyMoment (WetAPI.sp v).rainDiag h.brooch_bow h.brooch_turns stable (p h)
  intro D O v B a
  obtain ⟨q,h⟩ := (Eon.high_valid (S.arrow B) a).exists
  obtain ⟨α,k,lc,p⟩ := h.brooch_pattern (cameo v h)
  obtain ⟨s,fin,r⟩ := Clasp.daybook_reps lc (R.aim B).ker
  refine ⟨s,fin,Eventually.of_forall fun _ h e d => ?_⟩
  obtain ⟨_,m,t⟩ := r d
  have f := (p h).actual h.brooch_turns h.ker_le_brooch e t.subset
  have g := (p h).actual h.brooch_turns h.ker_le_brooch e t.symm.subset
  exact ⟨_,m,f.1.antisymm g.1,fun _ => (f.2 _).antisymm (g.2 _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
