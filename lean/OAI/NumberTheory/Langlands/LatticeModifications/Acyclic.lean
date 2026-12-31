module

public import OAI.NumberTheory.Langlands.LatticeModifications.GD
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetOrientation
public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
public import OAI.NumberTheory.Langlands.AG.BivHomotopy

/-! # Homotopy properties -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [BM (Space k)] [Biv (Space k)]

class JetAcyclic [Finite E] : Prop where
  acyclic {l : ℕ} (hl : 0 < l) : (isoJet.gd p k n E l).Acyclic

class JetHomotopy [JetOrientation p k n E] : Prop where
  lower {l m : ℕ} (hm : 0 < m) (h : (m : ℕ∞) ≤ l) :
    (isoJet.orientLower p k n E h).Homotopy (jetDim n E m - jetDim n E l : ℤ)

end OAI.NumberTheory.Langlands.LatticeModifications
