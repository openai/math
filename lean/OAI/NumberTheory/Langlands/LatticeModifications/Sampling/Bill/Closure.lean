module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.BulbClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.WhirProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureWeight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosurePruning
import OAI.NumberTheory.Langlands.AG.SlickProof
import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleCycle

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill

open AG Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

open Shape
attribute [local instance]
  weightAtlasAPI
  bedAPI_closed
  Ground.basisTheorem angleLawTheorem wingIsolationTheorem
  Ground.meadowQPTheorem
  roomLawTheorem
  pruning

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} [Finite σ] {Y : Deck O σ} {s : Y.special.gd.Pixel}
  {D : Setting R} {d : ℕ} {H : Hasse s d}

public theorem lights (v : Y.Firm d) (sel : Y.Selects s) (still : StillCenter s)
    (h : H.Proper (S.overhead O.level)) :
    Lights h := by
  have : S.WhirAPI := whirAPI fun h _ z => h.pull_graph z
  have : AG.Slick R.k := AG.slick _
  have : Bulb.API R.toGround := Bulb.api _
  exact Stem.lights v sel h still (terminal_whir v.sp h)

public theorem supply (v : Y.Firm d) (sel : Y.Selects s) (still : StillCenter s)
    (h : H.Proper (S.overhead O.level)) (r : Reading D O) :
    Nonempty (Registry H r) := by
  have : S.WhirAPI := whirAPI fun h _ z => h.pull_graph z
  exact registry h r v.sp sel (lights v sel still h)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
