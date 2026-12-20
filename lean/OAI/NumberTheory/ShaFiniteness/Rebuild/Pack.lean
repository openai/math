module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Credit

/-!
# Reconstruction input

Array of bins becoming arbitrarily thin, with positive limiting mass.
We use the fixed hyperfilter on ℕ for rows of the array. Equivalently,
all stated row averages are scores for the associated weighted scale.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace Pack

abbrev ultra : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

end Pack

structure Pack (D : Script) [TapeTheory] where
  S : ℕ → FS D
  J : ℕ → Type
  [finite (n : ℕ) : Fintype (J n)]
  bin (n : ℕ) (j : J n) : (S n).Bin
  e : Gate →* Gate
  respects (n j) : (bin n j).Respects e
  m : ℝ
  pos : 0 < m
  mass : Tendsto (fun n => ∑ j, (bin n j).mass) Pack.ultra (𝓝 m)
  mesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Pack.ultra, ∀ j, (bin n j).δ ≤ ε

attribute [instance] Pack.finite

namespace Pack

variable (P : Pack D)

abbrev I := Σ n, P.J n

abbrev b (i : P.I) := P.bin i.1 i.2

def credits (f : Fee D) (n) := ∑ j, (P.bin n j).credit f

/-- Menu request is affordable. -/
structure Fits (M : Menu) : Prop where
  sub (n : ℕ) : M ≤ (P.S n).menu
  bound (s : M) : ∃ C, ∀ᶠ n in ultra, P.credits (.ordinary s.val) n ≤ C


abbrev Cuts := ∀ i : P.I, (P.S i.1).tape.Cut

def lo : P.Cuts := fun i => (P.b i).lo
def hi : P.Cuts := fun i => (P.b i).hi

abbrev Hist := History D.K P.Cuts

/-- History evaluated on one bin. -/
abbrev run (B : P.Hist) (i : P.I) := B.instCut (fun X => X i)

def wt (X : P.Cuts) (n) := ∑ j, (P.bin n j).wt (X ⟨n,j⟩)

def value (B : P.Hist) (w) (n) := ∑ j, (P.bin n j).value (P.run B ⟨n,j⟩) w

def score (B : P.Hist) (X : P.Cuts) (n) :=
  ∑ j, (P.bin n j).score (P.run B ⟨n,j⟩) (X ⟨n,j⟩)

def Good (X : P.Cuts) : Prop := ∀ i, (P.b i).Good (X i)

/-- Domain where we additionally control vertical degree. -/
structure Bounded (X : P.Cuts) : Prop where
  fine (i) : (P.b i).Fine (X i)
  bound : ∃ C, ∀ᶠ n in ultra, C ≤ P.score [] X n

/-- A further history on bounded cuts. -/
structure Valid (B : P.Hist) : Prop where
  active : B.Active
  bounded : B.On P.Bounded

end Pack
end OAI.NumberTheory.ShaFiniteness
