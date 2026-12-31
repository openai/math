module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.JetDim
public import OAI.NumberTheory.Langlands.AG.Strong
public import OAI.NumberTheory.Langlands.AG.Op.Bind

/-! # Jet orientations

Data for orientations of the universal jet iso bundle, and lowerings between
these. Basic laws here; normalizations (digit convention) and further
properties elsewhere.
-/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [BM (Space k)] [Biv (Space k)]

variable (p k n E) in
/-- Orientations of lattice isomorphism spaces. -/
class JetOrientation where
  ends (l : ℕ) : Op (isoJet.ends p k n E l)
  lower {m l : ℕ} (h : (m : ℕ∞) ≤ l) : Op (isoJet.lower (p := p) (k := k) (n := n) (E := E) h)

variable [JetOrientation p k n E] {m l : ℕ}

namespace isoJet
variable (p k n E)

def orient (l : ℕ) : Op (ends p k n E l) := JetOrientation.ends l

def orientLower (h : (m : ℕ∞) ≤ l) :
    Op (lower h : isoJet p k n E l ⟶ _) :=
  JetOrientation.lower h

end isoJet

variable (p k n E) in
class JetOrientationLaws : Prop where
  strong (l : ℕ) : (isoJet.orient p k n E l).Strong (-jetDim n E l : ℤ)
  lower {m l : ℕ} (h : (m : ℕ∞) ≤ l) :
    (isoJet.orientLower p k n E h).Strong (jetDim n E m - jetDim n E l : ℤ)

  composite {m l : ℕ} (h : (m : ℕ∞) ≤ l) :
    (isoJet.orient p k n E m).thenAs (isoJet.orientLower p k n E h)
      (isoJet.lower_ends h) = isoJet.orient p k n E l

namespace isoBundle
variable {T : Space k}

def orient (l : ℕ) (i o : T ⟶ latSpace p k n E) : Op (base l i o) :=
  (isoJet.orient ..).base (isPullback ..)

def orientLower (i o : T ⟶ latSpace p k n E) (h : (m : ℕ∞) ≤ l) :
    Op (lower i o h) :=
  (isoJet.orientLower ..).base (isPullback_lower ..)

end isoBundle

end OAI.NumberTheory.Langlands.LatticeModifications
