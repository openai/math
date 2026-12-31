module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Concert
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WarmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PalmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CitiesClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

/-! # Activation kit for Stars and Aster -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG Wall Mint Aster
open scoped AG.Concrete

public theorem aster (R : Roster) [ReelBase R] [Subsingleton R.I] :
    ReelLegible R ∧ EAPI R.k ∧ Piezo R.k ∧ Project R.k ∧ ReelWarm R ∧ ScanAPI R ∧
    Lamp.GlowAPI R ∧ (∀ S : Shape R, CrownAPI S) ∧ Lamp.AllocationLaw R ∧ WrapAPI R.k := by
  have := chowField R.k R.p
  obtain ⟨home, _, alloc⟩ := lampCities R
  exact ⟨inferInstance, eAPI _, piezo, ⟨low_project R.toGround⟩,
    inferInstance, scanAPI _, home.toGlowAPI, crownAPI, alloc, wrapAPI _⟩

public theorem aster_grade (R : Roster) :
    BMLaws (Space R.k) ∧ CycleAPI R.k ∧ GradeLaw (Space R.k) ∧ HomogeneousSeeds (Space R.k) := by
  have := chowField R.k R.p
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
