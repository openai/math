module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RowSong
public import OAI.NumberTheory.Langlands.FundamentalCurve.LoopSong

/-! Interface for physical move availability, to use before actual alignment. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter _root_.Topology
open scoped CompactlySupported

open ED

structure Songs [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
    (L : T.Level) [L.CompactLaws] (v : Nat.Primes) : Prop where
  row : Dense {x | L.RowSong v x}
  loop {s p} : some v ∈ s → L.Forte s p → ∀ ε : ℝ, 0 < ε →
    ∃ q, L.Forte s q ∧ |q - p| ≤ ε • L.octave s ∧ L.LoopSong v s q

theorem songs_lie [Division] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [HaveLieLoop] [HaveLieRow] (q : LieQuotient T.K) [(lie q).CompactLaws] (v : Nat.Primes) :
    (lie q).Songs v where
  row := fun x => subset_closure (HaveLieRow.song q v x)
  loop {s p} hv hp ε he := by
    refine ⟨p,hp,?_,HaveLieLoop.song q hv hp⟩
    rw [sub_self, abs_zero]
    exact fun x => mul_nonneg he.le ((lie q).octave_nonneg s x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
