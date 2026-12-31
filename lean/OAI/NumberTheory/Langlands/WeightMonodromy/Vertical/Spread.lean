module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.API

/-!
# Vertical scenes with sharp control of loss on average

Extension used for the full pole theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open _root_.Filter

variable {G V : Type} [Group G] {C : Ac} [Abel C]
  {b : Board G V} {k n : ℕ} {c : ℝ} {ℓ : Length C ℝ} {X : C}

/-- An edge with one sample set and its bad mass budget. -/
def Scene.Spots (s : Scene b k c n ℓ X) (v : V) (y : ℝ)
    (g h : G) (U : Set V) (loss : ℝ) : Prop :=
  ∃ L : Layout X (s.I × s.I),
    L.defect ℓ ≤ err n ∧
    L.Refines ℓ (s.low g) Prod.fst (err n) ∧
    L.Refines ℓ (s.high v y h).layout Prod.snd (err n) ∧
    ℓ.sb (L.split.part {i | ¬ b.Linked c n U y (g * s.t i.1) (h * s.t i.2)}) ≤ loss

/-- One can move a shift and label inside a late window
to ensure the average loss is nearly controlled by omitted density.
`w` is a half-width, required to be large. -/
def Scene.Spread (s : Scene b k c n ℓ X) (D ε : ℝ) : Prop :=
  ∀ {v y t w}, v ∈ b.tests → y ∈ window n → D ≤ w → y+w ≤ t → t+w ≤ n →
    ∀ {U} {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → b.missing U t w ≤ δ * (2*w) →
    ∀ {ι : Type} [Fintype ι] (g : ι → G),
      ∃ (j : ℕ) (h : G) (fee : ι → ℝ),
        |y+j*b.logQ v - t| + c ≤ w ∧ (∑ i, fee i) ≤ Fintype.card ι * (δ+ε) ∧
        ∀ i, s.Spots v (y+j*b.logQ v) (g i) h U (fee i)

def Board.RichSpread (b : Board G V) : Prop :=
  ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ D, ∀ᶠ n in atTop,
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (r : ℝ), 0 < r →
      ∃ s : Show b k c n Ω, s.panel.rate = r ∧ s.scene.Spread D ε

structure SpreadAPI : Prop where
  rich {F K : Type} [Field F] [NumberField F]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {R : Rows (AbsGal F) K} {T : Set (FinPlace F)} :
    Fit R T → (galBoard R.Congr T).RichSpread

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
