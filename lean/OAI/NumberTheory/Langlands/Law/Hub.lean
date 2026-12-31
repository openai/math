module

public import OAI.NumberTheory.Langlands.Law.Observation
public import OAI.NumberTheory.Langlands.ActionA.ModCocone.Cocone

/-! # Internal attainment on a joining shape -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open ActionA

variable {C A : Ac.{0}} [Tensor A]

abbrev Hub (S : ActionA C A) :=
  ModCocone (ModFun.id S) (ModFun.id S)

variable {S : ActionA C A} (J : Hub S)

namespace Hub

abbrev L := (ModFun.id S).seq J.left
abbrev R := (ModFun.id S).seq J.right

abbrev rail : Rail C J.cat :=
  ⟨J.L.toAF,J.R.toAF,J.bridge.toAT⟩

def roll (a : A) :
    Rail.JointIso (J.rail.post (J.action.right a)) (J.rail.pre (S.right a)) where
  l := J.L.isoMove.right a
  rgt := J.R.isoMove.right a
  sq x := J.bridge.natural_move x a

end Hub

variable [Serre.Available.{0}] [Abel A] [Measured A] [TensorMeasured A]

class Hub.API : Prop where
  peak {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [AllLengths A] [QLinear A]
    (hs : HasSeed A) {S : ActionA C A} (J : Hub S) (hg : J.Good)
    (F G : AF C A) (p : IsBalanced S (own F)) (q : IsBalanced S (own G)) :
    ∃ (I : Type) (U : UFrame I) (Z : AF J.cat (Step U A)) (T : TLaw J.cat A),
      Descends T Z ∧ IsBalanced J.action T ∧
      T.pull J.rail.left = own F ∧ T.pull J.rail.right = own G ∧
      PPObs.Covers S F G (J.rail.post Z)

end OAI.NumberTheory.Langlands.Law
