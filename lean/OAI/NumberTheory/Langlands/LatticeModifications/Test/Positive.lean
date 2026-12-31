module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
import OAI.NumberTheory.Langlands.Fractions.DGFractions
import OAI.NumberTheory.Langlands.DG.Full
import OAI.NumberTheory.Langlands.DG.BarMono
import OAI.NumberTheory.Langlands.DG.TwHull

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


/-!
# Localization on a resolving packet domain

Restriction to fractions in the smaller category via augmentations.
Consequences include the enhanced universal property.
-/

namespace Test

variable {ι : Type} (S : Test ι) (p : S.Packet → Prop)

section Morita

variable [MoritaLaw]

theorem mono_q : S.q.barMap.Mono := S.Tw.quotient_mono _

theorem mono_embed : S.embed.barMap.Mono := by
  rw [embed,DGCat.Obj.comp_barMap]
  exact S.mono_q.comp (tw.ι_mono _)

theorem mono_qOn : (S.qOn p).barMap.Mono := by
  rw [qOn,DGCat.Obj.comp_barMap]
  exact S.mono_q.comp (cpx.mono_map_inc p)

theorem mono_embedOn : (S.embedOn p).barMap.Mono := by
  rw [embedOn,DGCat.Obj.comp_barMap]
  exact (S.mono_qOn p).comp (tw.ι_mono _)

theorem pre_q (D : DGCat) [Stable D] : (S.q.pre D).QFF :=
  S.Tw.quotient_qff _ _

theorem pre_embed (D : DGCat) [Stable D] : (S.embed.pre D).QFF := by
  rw [embed,DGCat.Obj.comp_pre]
  exact (tw.pre_ι _ _).2.1.comp (S.pre_q D)

theorem generates : S.T.Generates S.gen.obj :=
  (tw.ι_gen _).map (S.Tw.quotient_gen _) S.q.exact

theorem desc {D : DGCat} [Stable D] (F : Enh S.Tw D)
    (k : ∀ X, S.rel X → IsZero (F.ob X)) :
    ∃ G : Enh S.T D, G.comp S.q = F :=
  S.Tw.quotient_desc _ F k

end Morita

namespace ResolvesOn

variable {S p} (h : S.ResolvesOn p)

include h

theorem augment (X : S.Tw.Obj) :
    ∃ (Y : (cpx (FullDom p)).Obj) (f : X ⟶ (cpx.map (FullDom.inc p)).obj Y),
      IsIso (S.q.h.map f) := by
  obtain ⟨Y,s,f,hf⟩ := h X
  exact ⟨cpx.scope p Y s,f,hf⟩

variable [RoofLaw]

theorem fractions : Fractions (S.nullOn p) (S.qOn p).h := by
  rw [qOn,DGCat.Obj.comp_h,Strict.enh_h]
  have := (cpx.qff_map_inc p).full
  have : ((cpx.map (FullDom.inc p)).h ⋙ S.q.h).Additive := by infer_instance
  exact S.verdier.toFractions.restrict
    (A := S.Tw.triCat) (B := S.T.triCat) (C := (cpx (FullDom p)).triCat)
    (cpx.map (FullDom.inc p)).h
    ((cpx.map (FullDom.inc p)).exact.comp S.q.exact) h.augment

/-- Resolution theorem on a packet domain. -/
theorem verdier : IsVerdier (S.nullOn p) (S.qOn p) :=
  h.fractions.isVerdier

theorem pre_qOn (D : DGCat) [Stable D] : ((S.qOn p).pre D).QFF :=
  h.fractions.pre_qff D

theorem pre_embedOn (D : DGCat) [Stable D] : ((S.embedOn p).pre D).QFF := by
  rw [embedOn,DGCat.Obj.comp_pre]
  exact (tw.pre_ι _ _).2.1.comp (h.pre_qOn D)

theorem gen : S.T.Generates (S.embedOn p).ob := by
  have := h.fractions.essSurj
  exact (tw.ι_gen _).map (DGCat.Generates.of_essSurj (S.qOn p).h) (S.qOn p).exact

theorem desc {D : DGCat} [Stable D] (F : Enh (cpx (FullDom p)) D)
    (k : ∀ X, S.nullOn p X → IsZero (F.ob X)) :
    ∃ G : Enh S.T D, G.comp (S.qOn p) = F :=
  h.fractions.desc_eq (S.mono_qOn p) F k

end ResolvesOn
end Test
end OAI.NumberTheory.Langlands.LatticeModifications
