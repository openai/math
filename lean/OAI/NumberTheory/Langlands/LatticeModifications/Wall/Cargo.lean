module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Buoy
public import OAI.NumberTheory.Langlands.AG.ChowBuild
import OAI.NumberTheory.Langlands.AG.ECy.Top

/-!
# Cargo rises. Effectiveness and chart formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

private lemma mini_effective {k : Type} [Field k] [BM (Space k)] [Biv (Space k)]
    [ChartChow k] [ChartDimAPI k] [ECyAPI k] {X Y : Space k} {n : ℤ}
    (hx : Charted X) (hy : Charted Y) (dx : DimLE X n)
    {f : Y ⟶ X} (hf : MiniEtale f) {z : ECy X n} (h : z.Effective) :
    ECy.Effective (ECy.pull f z) := by
  obtain ⟨_,_,hu,hs⟩ := hy.atlas
  refine .of_eval hy (hf.dimLE hy hx dx) hu (fun y _ => hs y) ?_
  rw [hf.eval_pull hu]
  exact h.eval hx dx (hf hu)

namespace Brooke

variable {R : Roster} {S : Shape R}
variable {O : Layer S}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [NeZero O.level]
variable {P : Payload R.k}

abbrev deep (O : Layer S) [NeZero O.level] (P : Payload R.k) :=
  boxOp (prod.isPullback ..) O.totalWaterOp P.op


variable [Sound R] [ChartDimAPI R.k]
variable [ECyAPI R.k] [ChowPointAPI R.k]
variable [MiniEtaleAPI R.k]
variable [Gauge R]

lemma cargo_facts [Tide R] [ChartPullFlat R.k] (ho : O.Valid) (hp : P.Valid) :
    ECy.Effective (O.cargo P) ∧
      ∀ {U : Space R.k} {u : U ⟶ Quay O P}, PQPChart u →
        ECy.eval u (O.cargo P) =
          ((deep O P).chain (flatOp (u ≫ cross P O.forget))).eval (ptClass _) := by
  have r := prod.isPullback (Strand S O.level) P.space
  have hx := Bay.strand S O.level
  have dx := strand_dim S O.level
  have hy := rect_perfect r hx hp.pqp
  have dy := load_dim hp r hx.charted dx (add_dt O P)
  have dw : (deep O P).HasDegree (-(D O P + 1)) :=
    box_degree r (strand_degree O) hp.degree (add_dt ..)
  have t := cross_pb P O.forget
  have hc := (mini ho).base ho.charted hx.charted hy.charted t
  have eq : ECy.pull (cross P O.forget) (waterOf (deep O P) (D O P + 1)) = O.cargo P := by
    rw [Layer.cargo, stream_def, deep,
      box_water hx hy r (strand_degree O) hp.degree dy (add_dt ..)]
    exact pull_load hp r (prod.isPullback ..) t rfl hx.charted ho.charted
      (mini ho) dx (add_dt O P) _
  rw [← eq]

  constructor
  · apply mini_effective hy.charted (quay_charted ho hp) dy hc
    refine .of_eval hy.charted dy hy.chart (fun y _ => ⟨y,by simp⟩) ?_
    rw [eval_water hy dw]
    exact Tide.strand O hp
  · intro U u hu
    let := hu.good
    let := hy.good
    rw [hc.eval_pull hu, ← ECy.etPull_eval_id hy (hc hu), eval_water hy dw,
      Op.chain, Op.thenAs_eval _ _ _ (.of_good _), etPull_flat]


variable {O' : Layer S} [NeZero O'.level]

lemma cargo_rise (ho : O.Valid) (ho' : O'.Valid) (hp : P.Valid)
    (f : O'.Map O) (he : f.e = 1) {β : Op (S.forget f.le)} (h : S.RiseOp f.le β) :
    (total f β).app (cross_pb P f.map) _ (O.cargo P) = O'.cargo P := by
  have v := ((total_square f ho ho' he).valid h.degree).at_cap (cross_pb P f.map)
    ho.charted ho'.charted (quay_charted ho hp) (quay_charted ho' hp)
  have e := v.comm (space_dim ho) (space_dim ho') (quay_dim ho hp) (quay_dim ho' hp)
    (by omega) (sub_dt ..) (load_proper hp (prod.isPullback ..)).rep
    (load_degree hp (prod.isPullback ..) (add_dt ..)) O.streamWater
  rw [load_base P (prod.isPullback ..) (prod.isPullback ..) (cross_pb P f.map) rfl,
    stream_rise ho ho' f he h] at e
  exact e.symm

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
