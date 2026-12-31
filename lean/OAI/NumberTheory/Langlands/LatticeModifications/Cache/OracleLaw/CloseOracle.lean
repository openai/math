module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.CacheOracle
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Oracle.Oracle

/-!
Closure signature.

Proof of OracleLaw, by
partition approximation of assemblies and
Sky grid uniqueness.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

theorem OracleLaw.proved : OracleLaw := by
  exact Oracle.law

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
