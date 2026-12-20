module

public import OAI.NumberTheory.RankCircuits.Sharp.Encoder
public import OAI.NumberTheory.RankCircuits.Sharp.Zoom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Encoder

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

/-- Low sensor band staffing: supply private slot mass `u`, shipping
tag requests scaled by u up to a small distortion. -/
def Supplies (soft : Bool) (a g : ℝ) (b : Band) (u : ℝ) (c : Band) : Prop :=
  ∀ w : ℝ, 0 < w → |log w - log u| ≤ exp (-4*g) →
    (b.scale w).Inside c ∧
    (soft = true → w * (a * c.mu) ≤ a * b.mu + exp (-g))

/-- Per-token error bound on log scale. `A` is an absolute parameter.
`t` is per-token precision. If thin mode, output is closer to the target bit. -/
def tokError (m : ℕ) (A t : ℝ) (thin : Bool) : ℝ :=
  if thin then m * exp (-t) - t else A * m * t

/-- Prefix multiplier. -/
def tint (ϖ : 𝓞 K) (m : ℕ) {L : ℕ} (j : Fin L) : 𝓞 K :=
  if j.val < m then 1 else ϖ

/-- How a token is addressed: focus, precision, width mode and input error vocabulary.
The output error vocabulary may depend on this, m, g and K (not frequency scales). -/
structure Address (K : Type) [Field K] where
  focus : Arch K
  t : ℝ
  thin : Bool
  pool : Finset K

abbrev Responses (K : Type) [Field K] := Address K → Finset K

/-- Payload plan. -/
structure Layout (L : ℕ) (d : Design K) where
  /-- Number of payload bit planes reserved per prefix lane. -/
  k : ℕ
  /-- Prefix code. -/
  p : Fin L → d.M → 𝓞 K
  /-- Bound on prefix signals (low). -/
  z : ℝ
  /-- Booster code. -/
  r : d.M → 𝓞 K
  /-- Token calls. -/
  T : Type
  [finite : Fintype T]
  atTok : T → Address K
  bit : T → d.M → ℤ
  coeff : T → K

attribute [instance] Layout.finite

/-- Admissible noise. -/
def Admissible (d : Design K) (i : d.I) (x : 𝓞 K) : Prop :=
  ∀ σ : Arch K, ‖σ x‖ ≤ exp (d.w i + d.prec i σ)

variable [NumberField K]


/-- Staffing one token slot from one sensor. Use `c` times the sensor
reading. Thus at zero noise one gets exactly the desired bit. The slot
error on admissible and specialized inputs lies in the prescribed
vocabulary. -/
structure Feed (d : Design K) (A : ℝ) (addr : Address K)
    (bit : d.M → ℤ) (i : d.I) (c : K) : Prop where
  half : Half c
  center s : c * d.center i s = bit s
  normal x : Admissible d i x →
    c * x ∈ addr.pool ∧
      ‖addr.focus (c * x)‖ ≤ exp (if addr.thin then -A * addr.t^2 else 100 * addr.t)
  special s :
    let y := c * (d.goal - d.center) i s
    y ∈ addr.pool ∧ ‖addr.focus y‖ ≤ exp (-A * addr.t^2)

namespace Layout

variable {m L : ℕ} {d : Design K}

def answer (l : Layout L d) (x : 𝓞 K) (s : d.M) (e : l.T → K) : K :=
  x + 2^(l.k*L) * (l.r s + ∑ j, l.coeff j * e j)

/-- Contract on a layout. Parameters A,B are the upstream token
and prefix constants; C is the downstream gate constant. -/
structure Valid (l : Layout L d) (ϖ : 𝓞 K) (soft : Bool) (m : ℕ)
    (a : ℝ) (b : Band) (g A B C : ℝ) (R : Responses K) : Prop where
  bits j s : l.bit j s = 0 ∨ l.bit j s = 1
  repr s : ∑ j, l.coeff j * l.bit j s = (l.r s : K)
  injective : Injective (fun s ↦ (l.r s, (fun i ↦ l.p i s), fun i ↦ (d.goal - d.center) i s))

  gap i s :
    (d.goal - d.center) i s = 0 ∨
      i ∈ d.pad ∧ (d.goal - d.center) i s = 1
  divisible i : i ∈ d.pad → ∀ s, (ϖ ∣ d.center i s ∨ (2 : 𝓞 K) ∣ d.center i s)

  lift j s s' : (2:𝓞 K)^l.k ∣ l.p j s - l.p j s' → l.p j s = l.p j s'
  nonneg : 0 ≤ l.z
  size j s (σ : Arch K) : ‖σ (l.p j s)‖ ≤ exp l.z
  pre j : ∃ i : d.I,
    Supplies soft a g b 1 (d.band i) ∧
    (∀ s, d.center i s = tint ϖ m j * l.p j s) ∧
    (∀ s x, Admissible d i x → ∀ σ : Arch K, ‖σ ↑(d.center i s + x)‖ ≤ exp l.z)

  tokens j : g ≤ (l.atTok j).t
  budget :
    ∑ j, exp (-(l.atTok j).t) ≤ finrank ℚ K * L * exp (-g) / 2
  booster j u : 1/A ≤ u → u ≤ A →
    ∃ i : d.I, Supplies soft a g b u (d.band i) ∧
      ∃ c, Feed d A (l.atTok j) (l.bit j) i c

  output (x : 𝓞 K)
      (hx : ∀ σ : Arch K, ‖σ x‖ ≤ exp (L*l.z + B*L*(g+log L)))
      (s : d.M) (special : Bool)
      (e : l.T → K)
      (he : ∀ j, e j ∈ R (l.atTok j) ∧ Half (e j))
      (he' : ∀ j, ‖(l.atTok j).focus (e j)‖ ≤
        exp (tokError m A (l.atTok j).t (special || (l.atTok j).thin))) :
    ∃ y : 𝓞 K, (y : K) = l.answer x s e ∧
      Cube (d.v + L * if soft && !special then C*g else exp (-g)) y

end Layout

/-- Interface: layout preparation. -/
def Layouts : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, A ≤ C ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (ϖ : 𝓞 K) (B : ℝ), 1 ≤ B →
      ∃ D : ℝ, B ≤ D ∧
        ∀ (soft : Bool) (m L : ℕ) (a : ℝ), Scale m L a →
          ∀ g : ℝ, C ≤ g → ∀ R : Responses K,
            ∃ U : ℝ, 1 ≤ U ∧
              ∀ w₀ : ℝ, ∀ᶠ v in atTop,
                ∀ b : Band, Fit a b →
                  ∃ d : Design K,
                    d.Good soft m L a b g C D U ∧
                    v ≤ d.v ∧ d.v ≤ v+1 ∧ (∀ i, w₀ ≤ d.w i) ∧
                    ∃ l : Layout L d, l.Valid ϖ soft m a b g A B C R

end Encoder

end OAI.NumberTheory.RankCircuits.Sharp
