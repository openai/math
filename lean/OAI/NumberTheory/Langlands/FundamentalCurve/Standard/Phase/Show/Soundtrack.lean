module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Ticket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WireEnd
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# A two-color frame action on the wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith Tower
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

open ED
open scoped InnerProductSpace

namespace Show
variable {T} [Division] [Algebra K0 B.k]
  {s : Stair T} {S : Cof} {y : T.high.height}
  {d : Type} [Fintype d] {D : Diagram d T.low.H.B}
  (U : Show s S y D)
variable [T.low.Running]

def diagonal : U.b.B →ₐ[B.k] T.high.wires.End U.w.baseObj :=
  (T.low.liftEnd U.w.baseObj).comp U.b.ρ

lemma hom_diag (r) :
    KEnd.hom (U.diagonal r) = T.high.liftArrow (U.coeff r) :=
  (T.low.hom_liftEnd _).trans (s.agrees _).symm

lemma strict_diag (r) :
    T.low.wires.Strict (KEnd.hom (U.diagonal r)) :=
  (T.low.strict_liftEnd _).mpr (U.b.operator _)

lemma rat_diag (r) :
    T.high.wires.rat (KEnd.hom (U.diagonal r)) :=
  (T.high.frame_good.pres U.w).rat_iff.mp
    (ApertureRules.raise T.high ((T.low.frame_good.pres U.w).rat_iff.mpr (U.strict_diag r).rat))

lemma comm_diag {e} (h : Thin e) (r) :
    let u := T.high.liftArrow (U.play e)
    let a := KEnd.hom (U.diagonal r)
    u ≫ₐ a = a ≫ₐ u := by
  dsimp only
  rw [U.hom_diag,← T.high.liftArrow_seq,← T.high.liftArrow_seq,(U.played h).2]

def accent : T.high.wires.End U.w.baseObj :=
  KEnd.hom.symm (T.high.liftArrow U.event)

omit [T.low.Running] in
lemma hom_accent : KEnd.hom U.accent = T.high.liftArrow U.event :=
  KEnd.hom.apply_symm_apply _

omit [T.low.Running] in
lemma idem_accent : IsIdempotentElem U.accent := by
  apply KEnd.hom.injective
  rw [map_mul,U.hom_accent]
  exact (T.high.liftArrow_seq _ _).symm.trans
    (congrArg _ (U.m.a.idem U.m.shown.thin))

lemma sync (r) : Commute U.accent (U.diagonal r) := by
  apply KEnd.hom.injective
  rw [map_mul,map_mul,U.hom_accent]
  exact (U.comm_diag U.m.shown.thin _).symm

/-- Two colors on the wire. -/
def track := twinHom U.diagonal U.idem_accent U.sync

lemma track_apply (r) :
    U.track r = U.accent * U.diagonal r.1 + (1 - U.accent) * U.diagonal r.2 :=
  twinHom_apply _ _ _ _

lemma track_diag (r) : U.track (r,r) = U.diagonal r := by
  rw [track_apply, ← add_mul,add_sub_cancel,one_mul]

lemma track_on : U.track (1,0) = U.accent := by
  simp [track_apply]

lemma hom_track (r) :
    KEnd.hom (U.track r) = T.high.liftArrow (U.dual r) := by
  rw [track_apply,map_add,map_mul,map_mul,map_sub,map_one,U.hom_accent,
    U.hom_diag,U.hom_diag,dual,T.high.liftArrow_add,T.high.liftArrow_seq,
    T.high.liftArrow_seq,T.high.liftArrow_sub,T.high.liftArrow_aid]
  rfl

lemma rat_track (r) :
    T.high.wires.rat (KEnd.hom (U.track r)) := by
  have a : T.high.wires.rat (KEnd.hom U.accent) := by
    rw [hom_accent]
    exact ⟨_, U.m.a.regular (U.b.strict 0) U.m.shown.thin,rfl⟩
  have e : U.track r = U.diagonal r.2 + U.accent * U.diagonal (r.1 - r.2) := by
    rw [track_apply,map_sub,mul_sub,sub_mul,one_mul]
    abel
  rw [e,map_add,map_mul]
  exact T.high.wires.score.rat_add (U.rat_diag _) (T.high.wires.seq.rat (U.rat_diag _) a)

end Show
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
