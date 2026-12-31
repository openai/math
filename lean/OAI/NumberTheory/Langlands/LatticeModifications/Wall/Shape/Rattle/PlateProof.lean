module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Exhibit

/-!
# Exhibit incidence calorie
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space GD

variable {R : Roster} {S : Shape R} (r : S.Rattle)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartChow R.k] [Good (pt R.k)]
  [ChernAPI R.k] [Crossing R.p R.k R.n R.E]

variable [ChartDimAPI R.k] [ECyAPI R.k] [ChowPointAPI R.k]
  [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
  [S.ExhibitLaw] [S.Nominal]

public lemma serve (pq : PerfectQP r.pool) (dim : DimLE r.pool S.dim)
    (hf : PQPProper (pb.snd r.flow r.wells)) (hd : r.token.HasDegree 0) :
    r.Plate := by
  have ca : PerfectQP S.arena := ExhibitLaw.arena
  refine ⟨ca, pq, dim, hf, ?_⟩
  intro b l m _ k port y hy ws len
  have sq := r.drain_sq m
  have sq' := r.aqueduct_sq k
  have ct : PerfectQP (S.trim m) := ExhibitLaw.trim m
  have := ct.good
  have ga := (S.sound_bridge k).rep.source
  have pg := (hf.bproper_of_target ca).base (sq'.paste_vert sq).flip
  have : ws.map (b.cream k) = (ws.map (b.base k.thick)).map (linePull (r.jug k)) :=
    (List.map_map ..).symm
  rw [this]
  refine S.exhibit k sq sq' pq dim hf (r.reed m).cart (r.rod k).cart _ (r.jug_arr k)
    _ (by rw [List.length_map,len]) (by simp [port]) _ ?_ r.punch
    (by rw [sub_self]; exact hd.base _) rfl y ?_
  · rw [map_list_prod,List.map_map,List.map_map]
    exact congrArg List.prod (List.map_congr_left fun _ _ => b.coat _ _)
  · unfold punch
    rw [hy, Op.thenAs_eval _ _ _ pg.rep, Op.base_base, Op.base_eval]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
