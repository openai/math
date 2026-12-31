module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick
public import OAI.NumberTheory.Langlands.DG.Quot
import OAI.NumberTheory.Langlands.DG.SeqUP

/-! Full faithfulness on signals bounded at each pin. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open CategoryTheory DG

variable {M : Type} {K : Shape} {R X Y : DGCat.{0}} [Stable X] [Stable Y]
    {P : Price X.triCat} {Q : Price Y.triCat} {j : Enh R X}

def Pins (P : Price X.triCat) (Q : Price Y.triCat) (F : Enh X (K ⤇ Y)) : Prop :=
  ∀ i, P.MapBounded Q ((vert _ i).enh.comp F).h

lemma both_pins (a : Nick M X (K ⤇ Y)) :
    a.Both (Pins P Q) ↔ ∀ i,
      (a.post (vert _ i).enh).Both (fun F => P.MapBounded Q F.h) :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma Pins.realizes {F : Enh X (K ⤇ Y)} (h : Pins P Q F)
    (dc : P.DirectComplete) (qc : Q.DirectComplete) :
    seq.Realizes (P.Pres j) j F :=
  seq.realizes_pointwise fun i => (h i).realizes_pres dc qc

variable [RoofLaw] [Stable R]

lemma realize_reflect (h : Hearth P j) {a b : Nick M X Y}
    (ra : a.Both (seq.Realizes (P.Pres j) j)) (rb : b.Both (seq.Realizes (P.Pres j) j))
    (e : a.pre j ≅ b.pre j) : Nonempty (a ≅ b) := by
  have up := h.pres.up Y
  obtain ⟨i,hi⟩ := up.lift_iso ra.1 rb.1 (Row.srcIso e)
  obtain ⟨u,hu⟩ := up.lift_iso ra.2 rb.2 (Row.tgtIso e)
  refine ⟨Row.isoMk i u fun m => (up.bijective _ _ ra.1 rb.2).1 ?_⟩
  beta_reduce
  rw [Functor.map_comp, Functor.map_comp, hi, hu]
  exact e.hom.comm m

lemma pins_reflect (h : Hearth P j) (qc : Q.DirectComplete)
    {a b : Nick M X (K ⤇ Y)}
    (ra : a.Both (Pins P Q)) (rb : b.Both (Pins P Q))
    (e : a.pre j ≅ b.pre j) : Nonempty (a ≅ b) :=
  realize_reflect h (ra.mono fun _ q => q.realizes h.dc qc)
    (rb.mono fun _ q => q.realizes h.dc qc) e

lemma realize_extend (h : Hearth P j)
    {good : Enh X Y → Prop} (g : ∀ F, good F → seq.Realizes (P.Pres j) j F)
    {a : Nick M R Y}
    (ok : a.Both fun F => ∃ G, good G ∧ Nonempty (G.comp j ≅ F)) :
    ∃ b : Nick M X Y, b.Both good ∧ Nonempty (b.pre j ≅ a) := by
  obtain ⟨⟨_,s,⟨i⟩⟩,_,t,⟨u⟩⟩ := ok
  obtain ⟨f,e,_⟩ := Row.map_ess (j.pre Y).h i u
    ((h.pres.up Y).bijective _ _ (g _ s) (g _ t)).2
  exact ⟨⟨_,_,f⟩, ⟨s,t⟩, ⟨e⟩⟩

lemma pipe_extend (h : Hearth P j) (qc : Q.DirectComplete)
    {a : Nick M R Y} (ok : a.Both (Pipe P j Q)) :
    ∃ b : Nick M X Y, b.Both (fun F => P.MapBounded Q F.h) ∧ Nonempty (b.pre j ≅ a) :=
  realize_extend h (fun _ g => g.realizes_pres h.dc qc) ok

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
