module

public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.CylinderAPI.Cylinder
import OAI.NumberTheory.Langlands.LatticeModifications.Source
import OAI.NumberTheory.Langlands.LatticeModifications.Effective

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

theorem jetAcyclic (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]
    [BM (Space k)] [Biv (Space k)] [CylinderAPI k p] :
    JetAcyclic p k n E where
  acyclic hl := GD.Effective.acyclic p (isoJet.effective p k n E hl)
    (isoJet.acyclic_src (by exact_mod_cast hl))

end OAI.NumberTheory.Langlands.LatticeModifications
