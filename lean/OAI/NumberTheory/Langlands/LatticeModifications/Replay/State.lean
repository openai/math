module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Signal

/-!
# Two-sweep induction states

The
`Vault` will store the long-tail comparison throughout the short sweep. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {C : TriCat.{0}}

def Remainder {X Y : C} (f : X ⟶ Y) (P : C → Prop) : Prop :=
  ∃ Z, ∃ g : Y ⟶ Z, C.tri f g ∧ P Z

/-- Phase-uncertainty width. -/
def wid (ε : ℝ) := 1/1024 + ε

/-- High modulo tiny. -/
def Mist (P : Price C) (ε μ : ℝ) (Y : C) : Prop :=
  ∃ H L, C.ext H Y L ∧ P.Ge (1 - wid ε) H ∧ P.mass L ≤ μ

variable {R : Route}

/-- Store with U- and V-families. -/
abbrev Store (R : Route) (i : ℕ) :=
  Set (R.X i).Act × Set (R.X i).Act

/-- Portable and in the well-priced positive belt. -/
structure Shelf (R : Route) (i n : ℕ) (ε : ℝ) (B : Set (R.X i).Act) : Prop where
  carry : R.carry i B
  phase (j : ℕ) : j ≤ n → ∀ X ∈ B,
    ((R.X i).P (R.G.gap j)).Icc (-(wid ε)) (wid ε) X

/-- The long positive truncation, as certified by its presentation.
Only the continuation `M` of this truncation will need extra comparison
arrows. -/
structure Vault (R : Route) (i : ℕ) (ε μ : ℝ) (B : Store R i) (M : (R.X i).Act) : Prop where
  shelf₁ : Shelf R i (turn R.G) ε B.1
  shelf₂ : Shelf R i (turn R.G) ε B.2
  holds :
    ∃ U ∈ B.1, ∃ V ∈ B.2, ∃ F H, (R.X i).Act.ext F U M ∧
      (R.X i).Act.ext V F H ∧ Mist (R.Q i) ε μ H ∧
      Mist ((R.X i).P (R.G.gap (turn R.G))) ε μ H

/-- X enters M monically (for floors a bit above base). -/
structure Entry (R : Route) (i : ℕ) (ε μ : ℝ) (B : Store R i) {X M : (R.X i).Act}
    (v : X ⟶ M) : Prop where
  vault : Vault R i ε μ B M
  mono : Remainder v ((R.Q i).Low (R.base + 1 + ε))

variable {i : ℕ}

/-- Comparison of the residual with the long positive truncation,
per sign. We allow adjoining tiny errors rather than killing them. -/
def Compare {X D M : (R.X i).Act} (x : Parcel R i X)
    (u : X ⟶ D) (v : X ⟶ M) (μ : ℝ) : Prop :=
  ∀ a, x.signs.ok a →
    ∃ N, ∃ w : D ⟶ N, ∃ b : M ⟶ N,
      u ≫ w = x.p.sign a ≫ v ≫ b ∧ Remainder b (fun Z => (R.Q i).mass Z ≤ μ)

/-- Residual bounds. k is the next attaching degree. At k=0 also ask
for a witness on shelf `L` to publish the boundary map. -/
structure Resid (R : Route) (i : ℕ) (k : ℤ) (ε h : ℝ) (L : Set (R.X i).Act)
    {X D : (R.X i).Act} (u : X ⟶ D) : Prop where
  budget : OnTrack R.G (R.port i) i k ε h D
  bound : Remainder u (fun A =>
    (R.Q i).Low (-k + wid ε) A ∧
      (k = 0 → Shelf R i 1 ε L ∧
        ∃ W ∈ L, ∃ F, (R.X i).Act.ext F A W ∧ (R.Q i).Low (-1 + wid ε) F))

/-- Before either sweep. Families fixed before trial t. -/
def Ready (s : Show R) (need : Prop) (a b : ℝ) (i : ℕ) : Prop :=
  ∀ ε, Small ε → ∀ μ, 0 < μ → ∃ B,
    ∃ᶠ t in atTop, ∃ X, ∃ x : Parcel R i X, Hot s t a b ε x ∧
      (need → ∃ M, ∃ v : X ⟶ M, Entry R i ε μ B v)

/-- During either sweep. Keep residual work bound fixed independently
of comparison error μ and store. L can depend on both. -/
def Vaulted (s : Show R) (need : Prop) (a b : ℝ) (i : ℕ) (k : ℤ) : Prop :=
  ∀ ε, Small ε → ∃ h, 0 < h ∧ ∀ μ, 0 < μ → ∃ B L,
    ∃ᶠ t in atTop, ∃ X, ∃ x : Parcel R i X, Hot s t a b ε x ∧
      ∃ D, ∃ u : X ⟶ D, Resid R i k ε h L u ∧
        (need → ∃ M, ∃ v : X ⟶ M, Entry R i ε μ B v ∧ Compare x u v μ)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
