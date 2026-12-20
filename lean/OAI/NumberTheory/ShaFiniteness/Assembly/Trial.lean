module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Winnable
public import OAI.NumberTheory.ShaFiniteness.Layout
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

/-- Testing dimensions (only one large *fixed* number of blocks is needed). -/
structure Dimensions (n k : ℕ) : Prop where
  blocks : (n : ℝ) = 1e100
  digits : (k : ℝ) = 4e10

/-- Target merit (includes n factor). -/
def target : ℝ := 1e65

def multiplier (u : Param) : ℝ := u.P * u.L / √u.h

section

variable (u : Param) (n k : ℕ)

/-- Marker word: full packet contents, one packet per step. -/
abbrev Word := Step n k → (u.Box × u.Γ) × Fin u.r

/-- Alphabet of the joint tag reading a_v. -/
abbrev Tags := Step n k → u.Γ

variable {u n k}

def tags (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : Word u n k) : Tags u n k :=
  fun step => tag q e (w step).1.1 (w step).1.2 (w step).2


def offset (τ : Fin k → u.Γ) (step : Step n k) (ℓ : Bool)
    (f : u.Box → u.Γ) (w : Word u n k) : u.Γ :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)

def moves (l : Layout u (Word u n k)) (τ : Fin k → u.Γ) : Moves n k :=
  fun step ℓ => range fun f => l.shift (offset τ step ℓ f)

end

variable [FlagTheory.{1}] {u : Param} {n k : ℕ}
  {V B : Type} [Fintype V] {w : V → ℝ}

def testR (s : Site w B) (q : V → Fin u.d → u.Γ)
    (l : Layout u (Word u n k)) (e : Fin u.d → ℤ) (v : V) : s.X :=
  dil (multiplier u) (s.meter.read (tags (q v) e ∘ l.mark))

def signal (s : Site w B) {M : Type} (l : Layout u M) : s.X :=
  dil (√u.g)⁻¹ (s.meter.read l.y)

def Ready (s : Site w B) (q : V → Fin u.d → u.Γ)
    (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k, Dimensions n k →
  ∀ (l : Layout u (Word u n k)) (τ : Fin k → u.Γ) (e : Fin u.d → ℤ),
    IsEdge e → (∀ v, Balanced (tags (q v) e ∘ l.mark)) →
      Winnable s.meter (moves l τ) (signal s l)
        (s.leaf (testR s q l e)) (fun a => bill a s.budget ≤ 21) target

end Assembly
end OAI.NumberTheory.ShaFiniteness
