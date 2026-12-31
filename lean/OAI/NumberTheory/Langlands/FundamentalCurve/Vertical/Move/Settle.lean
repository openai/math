module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MoveLevel

/-!
# Shifts stabilizing embedded stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (m : Move T x y)

namespace Move

/-- Shifts invisible on the old axes at level L. -/
def Quiet (L : T.Level) (u : J → T.Z) : Prop :=
  ∀ i, TimeGroup.map L.proj (u (m.f i)) = 1

variable {m} {L : T.Level}

omit [B.R.NeutralTensor] [Finite I] [Finite J] in
theorem Quiet.like {u} (h : m.Quiet L u) :
    (m.seq (motion u)).Like m L where
  f := rfl
  shift i := by
    change TimeGroup.map _ (_ * u _) = _
    rw [map_mul,h _,mul_one]

theorem Quiet.fix {u} (h : m.Quiet L u)
    {p : (T.prod I).pred X} (hp : (T.stages (fun _ => L)).mem p) :
    T.act u (m.emb p) = m.emb p := by
  rw [← emb_motion (x := y), ← emb_seq]
  exact h.like.emb hp

omit [B.R.NeutralTensor] [Finite I] [Finite J] in
theorem Quiet.scale {u} (h : m.Quiet L u) : scale (u y) = 1 := by
  have g := congrArg TimeGroup.scale (h x)
  rw [m.maps, scale_one] at g
  exact g

theorem settle [T.ProductLaws] (p : (T.prod J).pred X)
    (hp : ∀ u, m.Quiet L u → T.act u p = p) :
    ∃ q, (T.stages (fun _ => L)).mem q ∧ m.emb q = p := by
  have g : (T.stages (fun _ => L)).mem p :=
    fix_stage.mpr (fun u h => hp u (fun _ => h _))

  have a : ∃ q, T.reindex m.f q = p := by
    refine (T.reindex_iff _ _).mpr (fun j hj => T.mem_const.mpr (fun z => ?_))
    exact hp (T.here j z) (fun i => by
      rw [T.here_ne (fun h => hj ⟨i,h⟩),map_one])
  obtain ⟨q,rfl⟩ := a
  rw [reindex_mem_stages,mem_stages] at g
  refine ⟨T.act m.shift⁻¹ q, T.mem_stages.mpr (fun i => T.stage_stable _ _ _ (g i)), ?_⟩
  rw [emb_eq, ← act_mul,inv_mul_cancel,act_one]
  rfl

end Move
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
