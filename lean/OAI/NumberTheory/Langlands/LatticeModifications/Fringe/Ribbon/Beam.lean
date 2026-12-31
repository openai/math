module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Note
import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Flute

/-!
# Stave beam separates endpoints
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC _root_.CategoryTheory Witness

variable {p n d : ℕ} [Fact p.Prime]
  {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {X Y : Space k} {G : GD X} {s : GhostSystem p G n}
  [PerfectLocal p X] [PerfectLocal p G.arr] [IsScheme X]

theorem Ribbon.beam {w : Stave s d} (hw : w.Starts)
    (f : X ⟶ Y) (endpt : Dot Y → Lat p n k) (hinj : Function.Injective endpt)
    (e : ∀ x : Dot X, endpt (f.app x) = (w.atPt x).v (Fin.last d)) :
    Beam p f w.tone := by
  let M (x : Dot X) := endpt (f.app x)
  have hs (x) : M x ≤ Lat.std .. := by
    dsimp [M]
    rw [e]
    exact ((w.atPt x).anti_strip (Fin.zero_le _)).trans_eq (hw x)
  have gap (x) : (M x).mass = -(d:ℤ) := by
    have g := (w.atPt x).gap
    rw [← e, Ribbon.atPt_v, hw, Lat.mass_std] at g
    dsimp only [M]
    omega
  intro x y
  have : ∃ v : Fin d → Vec p n k,
      Good (M x) v ∧ (f.app x ≠ f.app y → ¬ Good (M y) v) := by
    by_cases ne : f.app x = f.app y
    · obtain ⟨v,hv⟩ := seed_exists (hs x) (gap x)
      exact ⟨v,hv.good,fun h => (h ne).elim⟩
    · obtain ⟨v,a,b⟩ := seed_distinct (hs x) (gap x) (hs y) (gap y) (hinj.ne ne)
      exact ⟨v,a,fun _ => b⟩
  obtain ⟨v,a,b⟩ := this
  refine ⟨fun z => ¬ Good (endpt z) v, ?_, not_not_intro a, b⟩
  simpa only [e] using Ribbon.flute hw v

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
