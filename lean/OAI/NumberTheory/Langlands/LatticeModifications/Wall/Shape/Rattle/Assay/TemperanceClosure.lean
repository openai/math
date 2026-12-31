module

public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossWind
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.StreamClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Grow
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.AG.Air
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure

/-! # Reading specialization after frame removal (concrete) -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Assay

open AG Space _root_.CategoryTheory
open scoped AG.Concrete LatticeModifications.Concrete

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {l l' : ℕ} [NeZero l]
  {p : r.Roll A M B l l'} {e : r.Hot → EStamp M.gd}
  {m : ℕ} {k : S.Fits m l} {k' : r.dst.Fits m l'}

/-- Criterion for both ratios of special cycles, with top-grade conditions. -/
public theorem frame_ratios
    (h : p.Wave e k k') :
    ∃ (_ : Good S.arena) (_ : Good (S.trim m))
      (_ : Good r.pool) (_ : Good (cistern r m)),
      (PerfectQP r.pool ∧ DimLE r.pool (S.dim : ℤ)) ∧
      (PerfectQP (cistern r m) ∧ DimLE (cistern r m) (size S m)) ∧
      (∀ (w : p.Wake e k k') (x : CH (cistern r m)), x = inner r ↔
        x ∈ grade _ (size S m) ∧
          (S.bridgeOp k).act (rawSq r k) x = push w.map p.spool.foam) ∧
      (∀ x : CH r.pool, x = bare r ↔
        x ∈ grade _ S.dim ∧ (S.leaveOrient m).act (retSq r m) x = inner r) := by
  have := angleLawTheorem R
  have ar : PerfectQP S.arena := ExhibitLaw.arena
  have tr : PerfectQP (S.trim m) := ExhibitLaw.trim _
  have pq : PerfectQP r.pool := h.reeds.rep (pb.isPullback ..) ar
  have c := cisternSize r k h.reeds tr
  have := ar.good
  have := tr.good
  have := pq.good
  have := c.1.good
  have w : Weights r := fun z => Corr.bare_degree z.a.rx z.a.ry
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨pq, ?_⟩, c,
    internal r w c.1 h, stripped r w⟩
  have wind : Op.Wind r.pool.toPt (S.dim : ℤ) := (poolWind r).base (pb.isPullback ..)
  exact wind.dimLE

/-- Enabling also the auxiliary dictionary readings (matrix, specialization
   and frame orientations; composition, pushforward and degree premises). -/
public theorem kit (R : Roster) :
    (Good (pt R.k) ∧ CycleAPI R.k ∧ FlatAPI R.k ∧ GrassChowAPI R.k ∧
      CarrierAPI R.k ∧ TotalChowAPI R.k ∧ ChowModelAPI R.k ∧ ChartDimAPI R.k ∧
      FlatCyclesAPI R.k ∧ ChowPointAPI R.k) ∧
    (JetOrientationLaws R.p R.k R.n R.E ∧ ChainOrientationLaws R.p R.k R.n R.E ∧
      PairProper R.p R.k R.n R.E ∧ CrossWind R.p R.k R.n R.E ∧ CrossingLaws R.p R.k R.n R.E) ∧
    (AngleLaw R ∧ TrimOrientLaws R ∧ ArenaLaws R) ∧
    (∀ S : Shape R, PerfectQP S.arena ∧ ∀ m : ℕ, PerfectQP (S.trim m)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨angleLawTheorem R, ?_, ?_⟩,
    fun _ => ⟨ExhibitLaw.arena, ExhibitLaw.trim⟩⟩ <;> infer_instance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Assay
