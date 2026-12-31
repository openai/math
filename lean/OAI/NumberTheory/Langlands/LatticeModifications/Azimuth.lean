module
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.ReserveSupply
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterSlot

/-! # Rank splitting for packet testers -/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Emission Supply

open PIT.Upper in
lemma PIT.Edict.scalene [Upper.Theorem] {I D κ : Type} {M : Machine I} [AddCommGroup D]
    (e : Edict M D κ) (b : e.Basic) (t : e.Turns True) : e.program.test.Scalene where
  nonneg p := (parcel p).nonneg
  groove := Upper.Theorem.pioneer b t
  split z r s hr hs := by
    obtain ⟨k,h⟩ := (reserves b).word z
    obtain ⟨p,hp,i⟩ := Slot.rank k r hr
    obtain ⟨q,hq,j⟩ := Slot.rank k s hs
    have l := (congrArg e.head.lab hp.tag).trans h
    have d := hp.tag.trans hq.tag.symm
    exact ⟨p,q,Plus.cone d b,Plus.total d b, l,(congrArg e.head.lab hq.tag).trans h,l,
      i,j,(rk_plus d).trans (congrArg₂ _ i j)⟩

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {b : x.Buttons}
  {s : ℕ → ℕ} {d : Deck U}


lemma Oriel.azimuth [Serre.Available.{0}]
    [Bare.Hand] [Forge.BurstLaw] [OpenWater] [KeystoneLaw] [Upper.Theorem]
    (h : x.Age U b s d F m) :
    (x.edict m U F).program.test.Scalene :=
  PIT.Edict.scalene _ h.keystone.basic (KeystoneLaw.kept h.keystone).flat.turns

end OAI.NumberTheory.Langlands.LatticeModifications
