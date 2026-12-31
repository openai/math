module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint
public import OAI.NumberTheory.Langlands.AG.Rule

/-! # Perfect locality of iso jets -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k}

instance : PerfectLocal p (isoJet p k n E l) :=
  inferInstanceAs (PerfectLocal p (isoJet.onPerfect ..).space)

instance : IsPerfect p (isoJet p k n E l) := PerfectLocal.isPerfect p

lemma isoJet.pLocal [PerfectRing A p] (x : isoJet p k n E l A) :
    PLocal p A (fun φ => ∃ L g, pt l L g = (isoJet ..).map φ x) := by
  intro q
  obtain ⟨s,hs,L,g,e⟩ := away x q
  refine ⟨s,hs, fun B φ h _ => ?_⟩
  dsimp only
  rw [← toAway_liftAway s φ h, Space.map_comp, ← e]
  exact ⟨_,_,(map_pt _ L g).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications
