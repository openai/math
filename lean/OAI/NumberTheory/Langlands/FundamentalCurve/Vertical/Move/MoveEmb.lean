module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MovePremise
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead

/-!
# Product cuts along a move
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (m : Move T x y)

namespace Move

omit [B.R.NeutralTensor] [Finite I] [Finite J] in
theorem factor_pos : 0 < m.factor := scale_pos _

theorem stages {L M : T.Level} (hl : L ≤ M)
    {p : (T.prod I).pred X} (hp : (T.stages (fun _ => L)).mem p) :
    (T.stages (fun _ => M)).mem (m.emb p) := by
  rw [emb_eq, reindex_mem_stages,T.mem_stages]
  exact fun i => T.stage_stable i M _ (T.stage_mono i hl (T.mem_stages.mp hp i))

theorem d_emb [T.ProductLaws] (p : (T.prod I).pred X) :
    T.d y (m.emb p) = (m.factor : EReal) * T.d x p := by
  have h := T.d_reindex m.f x (T.act m.shift p)
  rw [m.maps,T.d_act] at h
  exact h

theorem gamma [T.ProductLaws] (A : T.Atlas) [A.Valid] {w} (hw : 0 ≤ w)
    (p : (T.prod I).pred X) :
    ∃ q, T.actAt y (m.shift x) q = m.emb p ∧
      A.Γ y hw q = m.emb (A.Γ x hw p) := by
  let z := m.shift * T.here x (m.shift x)⁻¹
  have hz : z x = 1 := by simp [z]
  refine ⟨T.reindex m.f (T.act z p), ?_, ?_⟩

  · have h := T.actAt_reindex m.f x (m.shift x) (T.act z p)
    rw [m.maps] at h
    rw [h,actAt_eq,← act_mul]
    simp [z,emb_eq]
  · have h := A.Γ_reindex m.f x hw (T.act z p)
    rw [m.maps,A.Γ_act hz] at h
    rw [h]
    unfold z
    rw [act_mul,← actAt_eq,T.mem_const.mp (T.const_stable x _ (A.Γ_const x hw p))]
    rfl

end Move
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
