module

public import OAI.NumberTheory.Langlands.Panel.PanelBundle
public import OAI.NumberTheory.Langlands.EvalDefs
public import OAI.NumberTheory.Langlands.CutSeq
public import OAI.NumberTheory.Langlands.ScoreRep

/-!
# Macroscopic panel sessions

Evaluating pages in the limit across stages. Flags on the rank ultralimit lattice of
subobjects of J(X), i.e. the tight cone (no escaping squared norm).
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands.Panel

variable {τ : Type}

/-- Varying panels with chosen root objects of bounded length. -/
structure Session (U : UFrame τ) (Ω : τ → Type) where
  b (i : τ) : Bundle (Ω i)
  size : ∀ᶠ i in U.f, len _ (b i).X ≤ 16

namespace Session

variable {U : UFrame τ} {Ω : τ → Type} (S : Session U Ω)

abbrev C (i) := (S.b i).C
abbrev D (i) := (S.b i).D
abbrev P (i) : Panel (Ω i) (S.C i) (S.D i) := (S.b i).panel
abbrev X (i) : S.C i := (S.b i).X

/-- Suitable root objects. -/
def Suitable (Y : ∀ i, S.C i) : Prop := ∀ᶠ i in U.f, len _ (Y i) ≤ 16

/-- Change roots. -/
@[reducible] def focus (Y : ∀ i, S.C i) (hY : S.Suitable Y) : Session U Ω where
  b i := { S.b i with X := Y i }
  size := hY

/-- From normalized panels. -/
@[reducible] def ofNormal (U : UFrame τ) {rate : τ → ℝ}
    (P : ∀ i, Normal (Ω i) (rate i)) : Session U Ω where
  b i := (P i).toBundle
  size := .of_forall fun i => (P i).len_X.le.trans (by norm_num)

/-- Central limiting lattice context. -/
@[reducible] def cuts : CutSeq U where
  box i := ⟨Sb ((S.P i).J (S.X i))⟩
  bound := by
    refine ⟨16, ?_⟩
    filter_upwards [S.size] with i hi
    change rk (⊤ : Sb ((S.P i).J (S.X i))) ≤ _
    simpa [(S.P i).len_J] using hi

abbrev Flag := Score2 S.cuts.lat

/-- Sequences of layouts. -/
abbrev Layouts (ι : τ → Type) := ∀ i, Layout (S.X i) (ι i)

variable {ι κ : τ → Type}

/-- Packing defect tends to zero. -/
def Clean (L : S.Layouts ι) : Prop :=
  Tendsto (fun i => (L i).defect (len _)) U.f (𝓝 0)

/-- Macroscopic refinement. Use with clean layouts. -/
def Refines (L : S.Layouts ι) (M : S.Layouts κ) (f : ∀ i, ι i → κ i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (L i).Refines (len _) (M i) (f i) ε

/-- Macroscopic alignment. -/
def Aligns (L M : S.Layouts ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (L i).Aligns (len _) (M i) ε

/-- Uniform amplitude bound per unit length, all blocks. -/
def Calm (x : ∀ i, ι i → BookPoint (Ω i)) : Prop :=
  ∃ A : ℝ, ∀ᶠ i in U.f, (S.P i).Calm (x i) A

/-- Bounded amplitudes. -/
def Mild (z : ∀ i, BookPoint (Ω i)) : Prop :=
  ∃ A : ℝ, ∀ᶠ i in U.f, (S.P i).amp (z i) ≤ A

/-- Limit central evaluation, whenever it has a tight limit. -/
def eval (L : S.Layouts ι) (x : ∀ i, ι i → BookPoint (Ω i)) : S.Flag := by
  letI : Nonempty S.Flag := ⟨0⟩
  exact Classical.epsilon (S.cuts.lim.Rep (fun i => (S.P i).eval (L i) (x i)))

/-- Limit plain flag, whenever it has a tight limit. -/
def book (z : ∀ i, BookPoint (Ω i)) : S.Flag := by
  letI : Nonempty S.Flag := ⟨0⟩
  exact Classical.epsilon (S.cuts.lim.Rep (fun i => (S.P i).book (S.X i) (z i)))

end Session
end OAI.NumberTheory.Langlands.Panel
