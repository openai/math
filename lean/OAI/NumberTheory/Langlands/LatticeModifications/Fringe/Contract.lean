module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.StillRigid
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Gate
import OAI.Algebra.Langlands.Resultant.TesterProof

/-!
# The gate contraction theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open Algebra.Langlands

open AG Space QC _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k}
variable {Y : Space k} {d : ℕ}
open TopologicalSpace

/-- A separating collection of gate failures, pulled back from endpoints on dots. -/
def Beam (p : ℕ) (f : X ⟶ Y) (L : Fin d → Line X) : Prop :=
  ∀ x y : Dot X, ∃ Bad : Dot Y → Prop,
    Gate p L (fun z => Bad (f.app z)) ∧
    ¬ Bad (f.app x) ∧ (f.app x ≠ f.app y → Bad (f.app y))

/-- A homogeneous projective model (before taking image). -/
def ImageModel (f : X ⟶ Y) (L : Fin d → Line X) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (g : X ⟶ shineSpace k J),
    (∀ x y : Dot X, g.app x = g.app y ↔ f.app x = f.app y) ∧
    Pic.pull g (ProjSpace.O1 _ _).cls = ∑ i, (L i).cls

variable {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p] [IsAlgClosed k]
variable {f : X ⟶ Y} {L : Fin d → Line X}

theorem Beam.lit [CompactSpace X.Pt] (h : Beam p f L) (dense : Sharp X)
    (perfect : ∀ c : Chart X, PerfectRing c.A p) :
    Lit (roll L) (fun x y => f.app x = f.app y) := by
  obtain ⟨T,success⟩ := Resultant.tester_success (p := p) (k := k) (ι := Fin d)
  intro x y
  obtain ⟨B, gate, hx, hy⟩ := h x y
  obtain ⟨s,hs⟩ := gate.spark.section_exists success dense perfect
  refine ⟨s,mt (hs _).mp hx, ?_, fun hxy => (hs _).mpr (hy hxy)⟩
  intro z w e
  rw [hs, hs, e]

theorem Beam.contract {I : Interval (k := k) k}
    [CompactSpace X.Pt] [NoetherianSpace (X ×ₛ X).Pt]
    (h : Beam p f L) (dense : Sharp X)
    (perfect : ∀ c : Chart X, PerfectRing c.A p) (bright : Bright X)
    (solid : Solid f) (still : Still I f) : ImageModel f L := by
  obtain ⟨J, hJ, hn, g, hg, ⟨i⟩⟩ :=
    (h.lit dense perfect).shine (still.rigid solid bright _) bright
  refine ⟨J, hJ, hn, g, hg, ?_⟩
  rw [Pic.pull_cls, Line.cls_eq i, roll_cls]

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
