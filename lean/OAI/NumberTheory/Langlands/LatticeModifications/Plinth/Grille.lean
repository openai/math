module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Gate
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Turns and rays

One Grille is built at one Plinth, center depth and turn parameter.
It does **not** depend on a word or a speed. Arms grow along a
positive speed vector (in the cone). The opening test is per archimedean
fiber (one fixed label and offsets), and so allows adaptive grids.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plinth


open FieldSetup MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type*}

open Crystal Set Filter
open scoped _root_.Topology

variable {v : I → Venue l y} {k : ℕ} {U : UFrame I}
  (X : Plinth v k)

abbrev Index (S : FieldSetup F) := S.clock.Osc → ℕ

abbrev Regions (_ : Plinth v k) := (i : I) → Set ((v i).quake k).Pair

/-- A family of boxes at depths `β • d`, before imposing label conditions. -/
def tower (β : I → ℝ) (d : S.clock.Osc → ℝ) : X.Regions :=
  fun i => {x | ∃ r ∈ X.root i, x ∈ r.shell (X.base + β i • d)}

structure Grille where
  /-- Turn depth (relative to `base`). -/
  turn : I → S.clock.Osc → ℝ
  point : (i : I) → Index S → Option (((v i).quake k).Loupe X.reading)

namespace Grille

variable {X} (G : X.Grille)

/-- Root (the tower of depth `β • z`) contains all turn boxes. -/
def Rooted (U : UFrame I) (β : I → ℝ) (z : S.clock.Osc → ℝ) : Prop :=
  ∀ᶠ i in U.f, G.turn i ∈ X.cone ∧
    ∀ n, ∃ r ∈ G.point i n, r.shell (X.base + G.turn i) ⊆ X.tower β z i

/-- `w` is depth per unit ray parameter, in physical units (`R` arbitrary fixed). -/
def ray (w : I → S.clock.Osc → ℝ) (i : I) (n : Index S) (R : ℝ) :=
  {x | ∃ r ∈ G.point i n, x ∈ r.shell (X.base + G.turn i + R • w i)}


def arm (w : I → S.clock.Osc → ℝ) (n : I → Index S) (R : ℝ) : X.Regions :=
  fun i => G.ray w i (n i) R

def teeth (w : I → S.clock.Osc → ℝ) (q : I → S.clock.Osc → Finset ℕ) (R : ℝ) : X.Regions :=
  fun i => {x | ∃ n, (∀ j, n j ∈ q i j) ∧ x ∈ G.ray w i n R}

def Size (U : UFrame I) (β : I → ℝ) (w : I → S.clock.Osc → ℝ)
    (q : I → S.clock.Osc → Finset ℕ) (a : ℝ) : Prop :=
  ∀ j, Tendsto (fun i => ((q i j).card : ℝ) * β i / w i j) U.f (𝓝 a)

/-- Turn interpolation and grid opening for a predicate, typically
fitting at a given label and given offsets, uniformly within a region. -/
structure Entails (U : UFrame I) (β : I → ℝ) (z : S.clock.Osc → ℝ)
    (η : ℝ) (w : I → S.clock.Osc → ℝ)
    (D : X.Regions → ℝ → Prop) : Prop where
  reaches (n) : Reaches (D (X.tower β z)) (fun R => D (G.arm w n R))
  opens (q) (a : ℝ) : 0 < a → Size U β w q a →
    Opens z η a (D <| X.tower β ·) (fun R => D (G.teeth w q R))

lemma rooted_ray {G : X.Grille} {β z} (h : G.Rooted U β z)
    {w : I → S.clock.Osc → ℝ} (hw : ∀ᶠ i in U.f, 0 ≤ w i) :
    ∀ᶠ i in U.f, ∀ R ≥ 0, ∀ n, G.ray w i n R ⊆ X.tower β z i := by
  filter_upwards [h, hw] with i hi hi'
  rintro R hR n x ⟨r, hr, hx⟩
  obtain ⟨r', hr', hrx⟩ := hi.2 n
  cases Option.some.inj (hr.symm.trans hr')
  exact hrx (r.antitone_shell
    (le_add_of_nonneg_right (smul_nonneg hR hi')) hx)

end Grille

end OAI.NumberTheory.Langlands.LatticeModifications.Plinth
