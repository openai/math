module

public import OAI.NumberTheory.Langlands.Probe.PricingAPI

/-!
# Defect estimate: repairing a finite mesh

An approximate resolution on a segment F and two exact ones H,H', linked
via diagrams agreeing in a staircase pattern on three boxes (`Stairs`).
The Koszul totals of F are small and outer tails are cheap. Recover
a short modification with controlled tails at mesh price.
Applications use this with the charge estimate `DefectTheorem`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open DG Probe _root_.CategoryTheory

namespace Repair

variable {d : Unit → ℕ} {A : DGCat.{0}} {H H' : Diag (shape ℤ d) A}

/-- Raw diagrams (over line complexes). -/
abbrev Raw (d : Unit → ℕ) (A : DGCat.{0}) := Enh (cpx (Line ℤ d)) A

/-- Forget the probe marking. -/
abbrev raw (d : Unit → ℕ) (A : DGCat.{0}) :
    Diag (shape ℤ d) A ⥤ Raw d A :=
  ((spec ℤ d).incl.pull A).h

/-- A staircase of overlaps. -/
def Stairs (L m R : Unit → ℤ) (h : H ⟶ H') (F : Raw d A) : Prop :=
  ∃ (D D' : Raw d A) (u : (raw d A).obj H ⟶ D) (u' : (raw d A).obj H' ⟶ D')
    (v : F ⟶ D) (e : D ⟶ D'),
    u ≫ e = (raw d A).map h ≫ u' ∧
    (∀ x ∈ box d L, IsIso (atV u (corner d x))) ∧
    (∀ x ∈ box d m, IsIso (atV v (corner d x))) ∧
    (∀ x ∈ box d m, IsIso (atV u' (corner d x))) ∧
    (∀ x ∈ box d R, IsIso (atV (v ≫ e) (corner d x)))

variable [Stable A]

/-- A repair with error budget. -/
def Fixed (m : Unit → ℤ) (p : Price (cat ℤ d A).triCat) (h : H ⟶ H') (F : Raw d A)
    (φ δ : ℝ) : Prop :=
  ∃ (G M J : Diag (shape ℤ d) A) (i : G ⟶ H) (j : H ⟶ M) (k : M ⟶ H') (l : H' ⟶ J),
    j ≫ k = h ∧
    p.cost (i ≫ j) ≤ δ ∧
    p.cost (i ≫ j ≫ k ≫ l) ≤ δ ∧
    p.mass (p.lower (φ - 0.10) G) ≤ δ ∧
    p.mass (p.upper (φ + 0.10) G) ≤ δ ∧
    ∀ x ∈ box d m, Nonempty (M.ob (corner d x) ≅ F.ob (corner d x))

/-- Input estimates. Unit-step cubes tested for starts in `[L, R)` only. -/
structure Quiet (L R : Unit → ℤ) (P : Price A.triCat) (F : Raw d A) (φ δ : ℝ) : Prop where
  low : ∀ x ∈ box d L, P.mass (P.lower (φ - 0.08) (F.ob (corner d x))) ≤ δ
  high : ∀ x ∈ box d R, P.mass (P.upper (φ + 0.08) (F.ob (corner d x))) ≤ δ
  cube : ∀ x ∈ Set.Ico L R,
    P.mass (F.ob (ks d x () (show (0 : ℤ) ≤ 1 from zero_le_one))) ≤ δ

/-- The uniform repair guarantee at a given mesh. -/
def Budget (d : Unit → ℕ) (L m R : Unit → ℤ) (z : Unit → ℂ)
    (cost : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ {A : DGCat.{0}} [Stable A] {P : Price A.triCat} {p : Price (cat ℤ d A).triCat},
    MeshAccuracy d (tests ℤ d A) P p z 0.001 cost →
    ∀ {H H' : Diag (shape ℤ d) A} {h : H ⟶ H'} {F : Raw d A} {φ δ},
      Stairs L m R h F → Quiet L R P F φ δ → Fixed m p h F φ (C * δ)

end Repair

class DefectMeshTheorem : Prop where
  budget {d : Unit → ℕ} {L m R : Unit → ℤ} {z}
    (cost : ℝ → ℝ) (lm : L ≤ m) (mr : m ≤ R)
    (left : left d z (realInt L) ≤ 0.002) (right : right d z (realInt R) ≤ 0.002) :
    ∃ C, 0 < C ∧ Repair.Budget d L m R z cost C

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
