module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.SystemAPI.InverseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig.RigWire
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ETransportAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.LinkLimit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.FactorCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseCross

/-!
# Assembling slot fusion

We supply the rig by taking any reversal (no need that it underlie a
base duality), populating its prime places by reflection and
reversing all tapes to it. This gives finite wiring in the full
ambient setting. We then combine the three blocks under a valid base
to get the system.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

private lemma shines (r : Rig t P Q L) : r.Shines where
  cross {A} hA {_ _ _ _ _ _ X Y} w h hc := by
    refine Eq.trans ?_ (hA.reverse_cross h.reflects h.ad h.bc hc w).symm
    exact IsoA.hom_monic _ |>.cancel.mp <| (Turn.win_straight_hom h _).trans
      (h.reflects.windowMap_hom h.ad h.bc (A.S Y w) (A.S X w) _).symm

lemma places (r : Reversal R S) (h : P.Valid) :
    ∃ Q : PrimePlaces S, Q.Valid ∧ ∀ p, r.Reflects (P.place p) (Q.place p) := by
  let Q : PrimePlaces S := {
    place := fun p => r.place (P.place p)
    spec := fun p => (r.reflects _).spec (P.spec p)
  }
  refine ⟨Q, ⟨?_, ?_, ?_⟩, fun _ => r.reflects _⟩
  · exact fun hp => (r.reflects _).weight.trans (h.weight hp)
  · exact fun hp hq hne =>
      (r.reflects _).coprime (r.reflects _) (h.coprime hp hq hne)
  · intro p hp
    have := h.spec hp
    exact (r.reflects _).spec_good (P.spec p)

variable [EvalSimplex] [ReversalAPI] [ETape.ReversalAPI]
  [Fuse.CompareAPI] [Fuse.FaceAPI] [Fuse.StabilityAPI] [Fuse.ProductAPI]

theorem wiring [Ambient R] [Full R] (h : P.Valid) : Wiring t P L := by
  obtain ⟨S,⟨r⟩⟩ := exists_reversal R
  have := r.full
  have := r.ambient
  obtain ⟨Q,valid,hr⟩ := places r h
  have ready {A : ETape P L} (hA : A.Valid) : Fuse.Ready (A.rev r Q) := by
    have ht := hA.turns valid hr
    exact ⟨ht.valid, ht.full, rfl⟩
  intro u hu q
  let rig : Rig t P Q L := ⟨r,hr,valid,ready,u,hu,q⟩
  exact ⟨rig.wire, Rig.wire_good (shines rig)⟩

theorem systemAPI [Base.HaveHome] [HaveTiltTrick]
    [DiagonalAPI] [GoodModelAPI] [ETape.TransportAPI] : SystemAPI where
  exists_system B _ t L h seed := by
    have valid : B.P.Valid := seed.choose_spec.places
    exact (Wiring.evidence h seed (wiring valid)).system h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
