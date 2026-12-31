module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Legend
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Resolve
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Aperture
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.APIs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Soundings
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Playbook
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateJoint
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.PlaybookProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Cartier
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Splitting
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.ApertureRule
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EditionNZ
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Dive
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.ChamberRule
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureWeight
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ClosureCanopy
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Room
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.LocalDegreeClosure
import OAI.NumberTheory.Langlands.AG.Cup.Closure
import OAI.NumberTheory.Langlands.AG.ConstructibleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure
import OAI.NumberTheory.Langlands.AG.AffPosClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open scoped AG.Concrete Concrete

open Shape
attribute [local instance]
  weightAtlasAPI
  bedAPI_closed
  canopyAPI_closed
  J.allValid
  Ground.basisTheorem angleLawTheorem wingIsolationTheorem
  Ground.meadowQPTheorem
  roomLawTheorem
  AG.fiberDimAPI
  rateAPI_closed

public theorem fiducial {R : Roster} (S : Shape R) :
    Legend R.k ∧ Compass S ∧ Resolve S ∧
    Cadastre.Valid (edition S) ∧ ApertureRule S ∧ Certified (edition S) ∧ Soundings S := by
  have : S.WhirAPI := whirAPI fun h _ z => h.pull_graph z
  have : S.Canvas := canvas
  have : Reading.Steam R.k := Reading.steam
  exact ⟨legend, compass, resolve, edition_valid, apertureRule edition_valid, certify edition_valid,
    soundings_of (diviner_of chamberRule)⟩

public theorem playbook {R : Roster} (S : Shape R) :
    Playbook (edition S) := by
  exact playbook_of (fiducial S).2.2.2.2.2.1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
