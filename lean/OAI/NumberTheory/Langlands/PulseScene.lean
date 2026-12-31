module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Splits
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Defs
public import OAI.NumberTheory.Langlands.Digit.Period

/-!
# A Scene for a pulse

A period and exposure data as seen from a toric band at fixed clocks. No
compatibility conditions: in particular a Scene needn't arise from any toric datum.

Use `Scene.Good` for the good sectors (including 2 if applicable). `Screen`
is a test for a short denominator at such a sector. `Large` asks it to
work for arbitrary translates of the exposures too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications Period Compression Digit

/-- A bound on covering radius. -/
def LatticeModifications.Period.Net {ι : Type} [Fintype ι] [DecidableEq ι] (Λ : Period ι) (R : ℝ) : Prop :=
  ∀ x, ∃ y ∈ Λ.rat, dist x (Λ.phys y) ≤ R

namespace ArithmeticShtukas.Pulse

structure Scene (ι E κ : Type) [Fintype ι] [DecidableEq ι]
    [Field E] [NumberField E] where
  L : Lines ι E
  Λ : Period ι
  S : Sheet ι κ

namespace Scene

variable {ι E κ : Type} [Fintype ι] [DecidableEq ι] [Field E] [NumberField E]
  (s : Scene ι E κ) {p : Nat.Primes} (v : AbovePrime E p)

/-- A good sector. -/
structure Good : Prop where
  unram : v.val.ramIdx ℚ = 1
  splits : s.L.Splits v (s.Λ.fin p.val)

/-- A bound on the interval endpoints. -/
def Before (t : ℝ) : Prop :=
  ∀ a, s.S.hi a ≤ t

/-- Change the sheet. -/
def change {κ' : Type} (S' : Sheet ι κ') : Scene ι E κ' :=
  ⟨s.L, s.Λ, S'⟩

def translate (x : κ → ℝ) : Scene ι E κ :=
  s.change (s.S.translate x)

def recolor (σ : Gal(E/ℚ)) : Scene ι E κ :=
  s.change (s.S.recolor (s.L.perm σ))

variable [IsGalois ℚ E]

def θ : Equiv.Perm ι := s.L.perm (v.val.arFrob ℚ)

variable [Fintype κ]

/-- Sufficient as a lattice denominator for the germ of the
positive-duration path (assuming good). -/
def Screen (b : GL ι ℚ_[p.val]) : Prop :=
  ∀ u ∈ slit p.val, s.L.Within v (s.Λ.fin p.val) b
    fun i => s.S.times (logP p.val) (s.θ v) u i

/-- Sufficient at all translates, even if interval lengths are
increased by up to `r`. -/
def Large (b : GL ι ℚ_[p.val]) (r : ℝ) : Prop :=
  ∀ S' : Sheet ι κ, s.S.color = S'.color →
    (∀ a, S'.len a ≤ s.S.len a + r) → (s.change S').Screen v b

/-- Bounds used on a family of scenes. Cf. `pulse:size` with a
pointwise bound from bounded physical coordinates. -/
structure Fit (M : ℝ) : Prop where
  one_le : 1 ≤ M
  net : s.Λ.Net M
  gens : ∃ (n : ℕ) (g : Fin n → s.Λ.rat),
    AddSubgroup.closure (Set.range g) = ⊤ ∧ ∑ j, ‖s.Λ.phys (g j)‖ ≤ M
  arch : ∃ (e : E →+* ℂ) (B : ι → ℝ),
    (∀ (x : ι → ℚ) i, ‖e (s.L.coord x i)‖ ≤ Real.exp (B i) * ‖s.Λ.phys x‖) ∧
    (∀ i, s.L.avg B i ≤ M + s.L.avg s.S.mass i)
  monitors (σ g : Gal(E/ℚ)) : ∃ (p : Nat.Primes) (v : AbovePrime E p) (b : GL ι ℚ_[p.val]),
    s.Good v ∧ v.val.arFrob ℚ = g ∧ (s.recolor σ).Large v b 1 ∧ (s.Λ.atP b).Net M

end Scene

variable {ι E κ : Type} [Fintype ι] [DecidableEq ι] [Field E] [NumberField E]
  [IsGalois ℚ E] [Fintype κ]

/-- A family of scenes. Uniform estimates depend only on this family,
not on a choice of scene. -/
structure Fleet (F : Set (Scene ι E κ)) : Prop where
  finite : ((fun s => (s.L, s.Λ.rat)) '' F).Finite
  fit : ∃ M, ∀ s ∈ F, s.Fit M

end ArithmeticShtukas.Pulse
end OAI.NumberTheory.Langlands
