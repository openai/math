module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Spire
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.PassiveSticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sounding

/-!
# Specialization on a single issued wire

`shares_iff`: specialize a cut on the issued wire (such as a vanishing
subobject) directly via any annual representatives. Compared with
Shares on active representatives, this gives the same test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued

open scoped Ac
open ArithmeticIntersections Arith Supply Stereo Filter Cuisine Tide Stamp Anchor ArithmeticShtukas Choreo Emission Pair.Illum

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} (P : Stay W)
  {I : Type} {U : UFrame I}
  (m : (P.seat.script.theme I).Records)

lemma negative_dist {X : W.bg.N.op} {Y}
    (v : Mor ((model P).wire X) Y) (h : v.Epic) (b b' : Sb Y) :
    dist (negative P v b) (negative P v b') = dist b b' := by
  rw [negative, negative, WireSys.Emb.dist_app]
  refine le_antisymm (Mor.dist_pull_le ..) ?_
  have e := v.dist_push_le (v.pull b) (v.pull b')
  rwa [h.push_pull, h.push_pull] at e

variable [Reamp.{0}] [Serre.Available.{0}]

variable {P m}

variable (P U) in
abbrev plan := U.ranked fun _ => (model P).cat

variable {Fce : Face} (w : Pearl P.playing U m Fce)

omit [Serre.Available] in
lemma ok : ((Stamp.radio P m w.toBuoy).table U).Ok := w.slate.room

lemma vote (b : ∀ i, Sb (packet P m w.toBuoy i)) :
    ((Stamp.radio P m w.toBuoy).table U).vote (realize P m w.toBuoy b) =
      w.slate.solo.hom.push
        ((P.playing.see U).sub ((plan P U).sub w.slate.full b)) := by
  rw [Stereo.Table.vote_eq _ (ok w), w.slate.solo.push_eq_pull]
  congr 1
  exact ((plan P U).sendFamily_sub (U.ranked fun _ => P.playing.W.C) (fun i => i)
    (fun _ => P.playing.W.F) (U.pass_ranked _ (fun _ => P.playing.scale)) w.slate.full b).symm

theorem shares_iff (b : ∀ i, Sb (packet P m w.toBuoy i))
    (k : (Stamp.radio P m w.toBuoy).Domain)
    (takes : w.slate.Takes (((Stamp.radio P m w.toBuoy).table U).vote k)
      ((plan P U).sub w.slate.full b))
    (p : DomainLog P m w.toBuoy) :
    Shares P U m w.toBuoy (neg P m w.toBuoy k) p ↔
      Like U (fun i => negative P (issue P m w.toBuoy i) (b i)) (develop P m w.toBuoy p) := by
  have e : ((Stamp.radio P m w.toBuoy).table U).vote k =
      ((Stamp.radio P m w.toBuoy).table U).vote (realize P m w.toBuoy b) :=
    Eq.symm ((vote w b).trans takes)
  apply shares_passive _ _ _ _ (preimage P m w.toBuoy b)
  rw [← funext (neg_realize P m w.toBuoy b)]
  exact neg_like P m _ (ok w) _ _ e

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
