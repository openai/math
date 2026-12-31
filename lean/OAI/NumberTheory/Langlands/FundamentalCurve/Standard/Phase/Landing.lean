module

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Circle
import OAI.NumberTheory.Langlands.ArrowBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Stair from an inclusion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower WireSys
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

def Uphill (i : Incl T) : Prop :=
  T.low.D.sub.IsInclusion T.high.D.sub i

variable [ResolutionAPI false]

private theorem valid (L : T.Level) : (L.horiz false).Valid false :=
  L.D.sub.horiz_valid false (by simp)

lemma Uphill.cut {i : Incl T} (h : Uphill i) {X : B.R.NG} (p : (T.low.wire X).Cut) :
    T.high.liftCut (i.cut p) = T.low.liftCut p := by
  obtain ⟨q,rfl⟩ := (valid T.low).full p
  erw [Sub.IsInclusion.cut h]
  exact ((valid T.high).realize_cut _).trans ((valid T.low).realize_cut q).symm

lemma Uphill.arrow {i : Incl T} (h : Uphill i) {X : B.R.NG}
    (f : Mor (T.low.wire X).gen (T.low.wire X).gen) :
    T.high.liftArrow (i.arrow f) = T.low.liftArrow f := by
  change B.R.ng.map (T.high.liftArrow (i.arrow f)) = B.R.ng.map (T.low.liftArrow f)
  apply Mor.graph_injective
  erw [← Level.liftCut_genGraph,← Level.liftCut_genGraph,← i.cut_genGraph]
  exact h.cut (X := bip X X) _
variable [B.Valid] [T.Valid] [TowerCompletionAPI] [BasedLiftAPI false]

lemma ascend (T : Tower B) [T.Valid] :
    ∃ i : Incl T, Uphill i :=
  Sub.exists_inclusion T.low.quotient.sub_le le_rfl (valid _) (valid _)

lemma shifted (z : T.Z) :
    (T.high.horiz false).ScaledLift (T.high.horiz false).toArithModel
      (T.D.action.act z) (T.D.translate false z) :=
  (Extension.valid_horiz (by simp)).translated T.complete.scales z

variable [BasedUniqueAPI]

lemma lifted_iso {i : Incl T} (h : Uphill i) (k : T.K) :
    Nonempty ((i.toBasedTMap.seq (T.D.translate false (1,k))).Iso i.toBasedTMap) := by
  apply (BasedTMap.nonempty_iso_iff _ _ (valid T.low).generates (by simp) (by simp)).mpr
  intro X p
  obtain ⟨q,rfl⟩ := (valid T.low).full p
  rw [BasedTMap.seq_toBasedAddMap,BasedAddMap.seq_cut,Sub.IsInclusion.cut h,(shifted _).1]
  apply congrArg
  let u := Sub.inclusion (Sub.IsInclusion.le h) q
  have := T.scalar_unique
  have m : (TimeGroup.map T.low.proj).toMonoidHom (1,k) = 1 :=
    Prod.ext rfl (Subsingleton.elim _ _)
  apply T.D.sub.incl.injective
  have l := T.low.quotient.eval (1,k) q.property
  erw [m,T.low.D.eval_one q.property] at l
  exact (T.D.eval_incl _ u).symm.trans l
lemma mount_stair (T : Tower B) [T.Valid] :
    ∃ s : Stair T, Uphill s.i := by
  obtain ⟨i,h⟩ := ascend T
  have z (k : T.K) : Nonempty (Reset i (T.D.translate false (1,k))) := by
    obtain ⟨g⟩ := lifted_iso h k
    refine ⟨⟨g.g,fun X => ?_⟩⟩
    have y := g.gfits X
    exact (y.trans (congrArg IsoA.hom (i.toBasedAddMap.seq_giso
      (T.D.translate false (1,k)).toBasedAddMap X))).symm
  exact ⟨⟨i,h.arrow,fun k => (z k).some⟩,h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
