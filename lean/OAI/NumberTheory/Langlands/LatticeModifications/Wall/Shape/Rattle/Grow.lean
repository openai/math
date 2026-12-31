module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Reeds
public import OAI.NumberTheory.Langlands.Airlock
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.Functor
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Exhibit
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimStrong
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.AG.Air
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-! # Dimensions for incidences -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open Langlands
open Langlands.AG Space

variable {R : Roster} {S : Shape R} (r : S.Rattle)
  [ChowBM R.k] [Biv (Space R.k)] [PairProper R.p R.k R.n R.E]
  [ChowModelAPI R.k]

variable [ChartChow R.k] [ChartChowAPI R.k]

private lemma flow_rep : PQPRep r.flow := by
  intro U V a g b s hv
  let := ZeroCast.charP R.k R.p
  have := hv.good
  have : PerfectLocal R.p V := by
    obtain ⟨Y,_,⟨e⟩⟩ := hv.exists_model R.p
    exact (ZarEquiv.of_iso e.inv).perfectLocal R.p
  have : BProper r.flow := .pi_map fun _ => pair.fst_proper ..
  have := (this.base s).rep.source
  have := s.perfectLocal R.p
  have := ChowModelAPI.zariski U
  obtain ⟨Y,hy,m,h⟩ := good_model R.p U
  have := h.isIso
  exact ⟨R.p,inferInstance,inferInstance,inferInstance,Y,hy,⟨(asIso m).symm⟩⟩

omit [ChowBM R.k] [Biv (Space R.k)] [PairProper R.p R.k R.n R.E]
    [ChowModelAPI R.k] [ChartChow R.k] [ChartChowAPI R.k] in
private lemma higher {X Y : Space R.k} (f : X ⟶ Y) (b : Y ⟶ r.rivers) :
    ∃ u, IsPullback (pb.snd r.flow (f ≫ b)) u f (pb.snd r.flow b) :=
  ⟨pb.lift (pb.fst ..) (_ ≫ f) (pb.condition ..),
    by apply IsPullback.flip; exact .of_right (pb.isPullback ..) rfl (pb.isPullback ..)⟩

variable [CycleAPI R.k] [ChowPointAPI R.k] [S.ExhibitLaw]

public lemma reeds_of_wind (h : Op.Wind r.pool.toPt (S.dim : ℤ)) : r.Reeds where
  rep := flow_rep r
  size {m l} _ k := by
    have pq : PerfectQP r.pool :=
      flow_rep r (pb.isPullback ..) ExhibitLaw.arena
    have := pq.good
    obtain ⟨_,t⟩ := higher r (S.leave m) r.wells
    obtain ⟨pt,dt⟩ := ExhibitLaw.left t pq h.dimLE
    obtain ⟨_,s⟩ := higher r (S.bridge k) (S.leave m ≫ r.wells)
    exact ExhibitLaw.right k s pt dt


variable [Orientation R.k] [GrassChowAPI R.k] [FlatAPI R.k]
    [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [CrossWind R.p R.k R.n R.E]

section
omit [PairProper R.p R.k R.n R.E] [ChartChow R.k] [ChartChowAPI R.k]
  [CycleAPI R.k] [ChowPointAPI R.k] [S.ExhibitLaw]

public lemma poolWind : Op.Wind.Splice r.flow r.footWells S.footing (S.dim : ℤ) := by
  have aux := S.auxStrong
  rw [Finset.sum_neg_distrib] at aux
  refine poolWind_of_aux _ _ aux.wind ?_
  rw [S.dim_word_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum,add_comm]

public lemma hourglass [JetOrientation R.p R.k R.n R.E] [ArenaLaws R] (m : ℕ) :
    Op.Wind (pb.snd r.flow (S.retreat m ≫ r.footWells) ≫ S.foot m)
      ((R.jetDimens m : ℤ) + S.dim) :=
  (poolWind r).pre (ArenaLaws.retreat S m).wind

end

public lemma reeds : r.Reeds :=
  reeds_of_wind r ((poolWind r).base (pb.isPullback ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
