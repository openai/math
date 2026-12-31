module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Response
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Ripe
public import OAI.NumberTheory.Langlands.FPi
public import OAI.NumberTheory.Langlands.EN.TensPi

/-!
# Specification of one mixer

API requirement. Finite duration experiment, two recoding gates.
Paper 4 §36.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
namespace Mixer

open EN Compression ArithmeticIntersections.Meters

section
variable {ρ : Type} [Fintype ρ]

/-- Permutation internal to the interaction pattern of the matrix B. -/
structure Routed (B : Matrix ρ ρ ℚ) {M : ρ → Lab finiteKit}
    (g : Lab.Gate (.fpi M) (.fpi M)) : Prop where
  localize (s : ρ → Prop) (hs : ∀ i j, B i j ≠ 0 → (s i ↔ s j))
    (x y) (hxy : ∀ i, s i → x i = y i) :
    ∀ i, s i → g x i = g y i
  idle (i) (hi : ∀ j, i ≠ j → B i j = 0 ∧ B j i = 0)
    (x) : g x i = x i

structure Flow (lvl : ρ → ℕ) (B : Matrix ρ ρ ℚ) : Prop where
  diagonal (i) : B i i = 1
  step {i j} (ne : i ≠ j) (hb : B i j ≠ 0) : lvl j < lvl i

end

variable (ι : Type) [Fintype ι] [DecidableEq ι] (t : Tuner) (s : ℝ) (ρ : Type)
  [Fintype ρ]

abbrev letters (_ : ρ) := Ink.label t ι s


abbrev pack := Lab.fpi (letters ι t s ρ)

abbrev Gate := Lab.Gate (pack ι t s ρ) (pack ι t s ρ)

/-- A mixer for all brushes and swatches, for a choice of levels. -/
abbrev Router := Matrix ρ ρ ℚ → Sheet.Swatch ρ ι → Gate ι t s ρ

variable {ι t s ρ}

def temperature (H : Geo finiteKit) (z : ρ → ℝ) :
    State H (pack ι t s ρ) :=
  tensPi (.fpi _) fun i => anchor H _ (z i)

variable {p : Nat.Primes} {H : Geo finiteKit}

def run (P : PhysicalModel p H) (lvl : ρ → ℕ) (x : ρ → Sheet p ι) (D : ℝ) :
    State H (pack ι t s ρ) :=
  tensPi (.fpi _) fun i => played P (Ink.msg t ι s (lvl i)) (x i).T.Λ (x i).T.M D

def Baseline (ι : Type) [Fintype ι] (t : Tuner) (s : ℝ) (H : Geo finiteKit) (w : ℝ)
    (lvl : ρ → ℕ) (z : ρ → ℝ) :=
  ∑ i, z i * ((Ink.msg t ι s (lvl i)).weight + Fintype.card ι * cLen H w)

structure Works (lvl : ρ → ℕ) (g : Router ι t s ρ) : Prop where
  routed {B} (h : Flow lvl B) (F) : Routed B (g B F)
  fee {p : Nat.Primes} {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ}
    (ok : Player P w)
    {u : ℝ} (pos : 0 < u)
    (z : ρ → ℝ) (hz : ∀ i, z i ∈ Set.Icc 0 (cap s ^ 6 * u))
    (x : ρ → Sheet p ι)
    (hx : ∀ i, ∃ T₀, (x i).Valid s (depth s u) T₀)
    {B B' F F'} (h : Flow lvl B) (h' : Flow lvl B')
    (ready : Sheet.Ready x s B F) (late : Sheet.Ready x s B' F') :
    let D := depth s u
    |response (push (g B' F') (push (g B F) (run P lvl x D))) D 0 (temperature H z) -
        w * (Sheet.bill x (B' * B) z + Baseline ι t s H w lvl z)| ≤
      w * u * (pot s 0.003)⁻¹

end Mixer

/-- Interface requirement: one coarse-message mixer, to any sufficiently
high resolution. -/
class MixerAPI : Prop where
  eventually (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : Tuner) :
    ∀ᶠ s : ℝ in Filter.atTop, ∀ (ρ : Type) [Fintype ρ] [DecidableEq ρ]
        (_card : Fintype.card ρ ≤ cap s) (lvl : ρ → ℕ)
        (_hl : ∀ i, lvl i ≤ s ^ (0.25 : ℝ)),
      ∃ g : Mixer.Router ι t s ρ, Mixer.Works lvl g

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
