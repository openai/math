module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lens

/-!
# Stage motions and sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}
variable {L : J → T.Level} {e : Venue (T.stages L).sys} {w : ℝ}

/-- On a stage, the full action restricted. -/
def stageAct (L : J → T.Level) : (T.stages L).sys.RightAct (J → T.Z) :=
  (T.action J).restrict fun _ _ _ hp => T.mem_stages.mpr fun j =>
    (T.act_mem_stage ..).mpr (T.mem_stages.mp hp j)

namespace Mark

variable [T.ProductLaws]
variable {A : Mark (L y)} {hw : 0 ≤ w}
    {p : (T.stages L).sys.pred X}
    {q : (T.stages L).sys.pred (X ⊗ₒ A.wire hw)}

theorem leak_act_iff {z : J → T.Z} (hz : z y = 1) (p : (T.prod J).pred X) (r) :
    A.Leak y hw (T.act z p) (T.act z r) ↔ A.Leak y hw p r := by
  have test (f) (u) : A.test y hw (T.act z p) f u = T.act z (A.test y hw p f u) := by
    rw [Mark.test, Mark.test, T.actAt_act, (T.act z).app_sup, Emb.app_cyl, Emb.app_lcyl,
      T.act_enter_of_one hz]
    rw [hz]; exact Commute.one_left _
  simp_rw [Leak, test, Emb.gap_app]

theorem Reads.act (h : A.Reads hw p q) {z : J → T.Z} (hz : z y = 1) :
    A.Reads hw ((stageAct L).act z p) ((stageAct L).act z q) := by
  intro r
  rw [← (stageAct L).act_act_inv z r, Emb.app_le_app]
  exact (h _).trans (leak_act_iff hz _ _).symm

end Mark

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
