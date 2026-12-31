module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.PlateProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.RationProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Grow
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws

import OAI.NumberTheory.Langlands.AG.Air
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Toast from slot hyperplanes
-/

open CategoryTheory Filter
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space GD

variable {R : Roster} {S : Shape R} (r : S.Rattle)

private lemma plugs [S.BedAPI] [ChartedAPI R.k] (a : ArborLaw) :
    ∀ᶠ l in atTop, S.Socket l := by
  filter_upwards [a S, eventually_ge_atTop (1 + S.buffer)] with l tile high
  have : NeZero l := ⟨by omega⟩
  refine ⟨⟨zero_lt_one,?_⟩,tile.tiled, (S.bed l).charted,
    fun t hx => ((S.bed l).fresh.base t hx).1.reduced⟩
  rw [Shape.throttle]
  exact_mod_cast high

private lemma degree [BM (Space R.k)] [Biv (Space R.k)]
    [Crossing R.p R.k R.n R.E] [CorrMatrix R.p R.k R.n R.E] [CrossingLaws R.p R.k R.n R.E] :
    r.token.HasDegree 0 := by
  let _ := Fintype.ofFinite r.Hot
  rw [← show ∑ _ : r.Hot, (0 : ℤ) = 0 from Finset.sum_const_zero]
  exact Op.HasDegree.family (fun z => Corr.bare_degree z.a.rx z.a.ry)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [ChartChow R.k]
  [Crossing R.p R.k R.n R.E] [CorrMatrix R.p R.k R.n R.E]
variable [ChowModelAPI R.k] [ChartDimAPI R.k] [ECyAPI R.k]
  [CycleAPI R.k] [ChowPointAPI R.k] [FlatAPI R.k]
  [GrassChowAPI R.k] [ChernAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]
  [TileAPI R.k] [AmpleAPI] [Cup.API R.k]
variable [ChainOrientationLaws R.p R.k R.n R.E] [CrossWind R.p R.k R.n R.E]
  [PairProper R.p R.k R.n R.E] [CrossingLaws R.p R.k R.n R.E]
  [CourtyardAPI R.k] [ArenaLaws R] [TrimOrientLaws R] [AngleLaw R]
  [RiseAPI R] [S.ExhibitLaw] [S.Nominal] [S.BedAPI] [S.WeightLaw] [S.RateAPI]

public lemma tray (a : ArborLaw)
    (u : ∀ z : r.Hot, UniversallyClosed z.inlet)
    (s : ∀ z : r.Hot, Separated z.inlet)
    (ample : ∀ (z : r.Hot) (m : ℕ), 0 < (m : ℕ∞) →
      ∃ L : ELine (z.canalGD m), RelAmple (z.pane m) L.val) :
    r.ToastAPI where
  sockets := plugs a
  ration w lens soc := Roll.ration w r.reeds lens soc
    (fun z => (u z).base (z.edge _))
    (fun z => ample z _ (Fits.pos ‹_›))
  plate := by
    have pr : PQPProper r.flow := {
      rep := r.reeds.rep
      separated := Space.pi.map_stable (fun f => Separated f)
        (fun _ _ => Affine.separated (.of_isIso _))
        Separated.comp (fun h t => h.base t) s
      universallyClosed := Space.pi.map_stable (fun f => UniversallyClosed f)
        (fun _ _ => ClosedImm.universallyClosed (.of_isIso _)) UniversallyClosed.comp
        (fun h t => h.base t) u }
    have pq : PerfectQP r.pool := pr.rep (pb.isPullback ..) ExhibitLaw.arena
    have wind : Op.Wind r.pool.toPt (S.dim : ℤ) := (r.poolWind).base (pb.isPullback ..)
    have := pq.good
    exact r.serve pq wind.dimLE (pr.base (pb.isPullback ..)) r.degree

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
