module

public import OAI.Optimization.Langlands.Thermal.Arena
public import OAI.NumberTheory.Langlands.Degree.HNDefs

/-!
# Limiting game interface

Lens = the limit charged lattice (here we only record the leg
valuations ν). Pulse = a probe placement and linear-response field p
on a lens. A family of lenses can always take a fresh extension with
a pulse satisfying the thermal energy bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

structure Lens (C : Climate) where
  K : Type u
  [lat : CompleteLattice K]
  [ranked : Ranked K]
  [ok : CutOK K]
  norm : rk (⊤ : K) = 1
  ν : C.Leg → K → ℝ
  bot (l) : ν l ⊥ = 0
  mono (l) : Monotone (ν l)
  valuation (l x y) : ν l (x ⊔ y) + ν l (x ⊓ y) = ν l x + ν l y
  root (x) : ν none x = rk x
  balance (x) : 𝔼 i, ν (some i) x = rk x

attribute [instance] Lens.lat Lens.ranked Lens.ok

variable {C : Climate}

namespace Lens

variable (W : Lens C)

def M (i : C.Index) : ℝ := W.ν (some i) ⊤

theorem total : 𝔼 i, W.M i = 1 := (W.balance ⊤).trans W.norm

def v₂ (P : Probe C) : ℝ :=
  C.θ * (P.G none).d2 0 ^ 2 + C.r * 𝔼 i, W.M i * (P.G (some i)).d2 0 ^ 2

/-- Posterior collision control: even selecting one index per cell
of a finite grading, the total selected mass isn't large. -/
def Mixed : Prop :=
  ∀ (n : ℕ) (u : Fin (n+1) → W.K) (i : Fin n → C.Index),
    Monotone u → u 0 = ⊥ → u (Fin.last n) = ⊤ →
    ∑ j, (W.ν (some (i j)) (u j.succ) - W.ν (some (i j)) (u j.castSucc)) ≤ C.N / (2 : ℝ)

end Lens

structure Pulse (P : Probe C) (W : Lens C) where
  e : RankHom P.L W.K
  unit : e.scale = 1
  product (l y) : W.ν l (e y) = W.ν l ⊤ * rk y
  /-- Charge, vanishing on the probe. -/
  h : W.K → EReal
  nonneg (x) : 0 ≤ h x
  free (y) : h (e y) = 0
  /-- Response at scale c. -/
  p : ℝ → C.Leg → Score P.L → W.K → ℝ
  inc {c : ℝ} (hc : 0 < c) (l) {T T' : Score P.L} (hT : T.Bounded) (hT' : T'.Bounded)
      (he : T ≤ T') {x y} (hxy : x ≤ y) :
    p c l T y - p c l T x ≤ p c l T' y - p c l T' x
  const {c : ℝ} (hc : 0 < c) (l) (k : ℝ) (x) :
    p c l (Score.constant k) x = k * W.ν l x
  rect {c : ℝ} (hc : 0 < c) (l) {T : Score P.L} (hT : T.Bounded) (y) :
    p c l T (e y) = W.ν l ⊤ * T.pair (Score.ind y)
  concave (l) {T T' : Score P.L} (hT : T.Bounded) (hT' : T'.Bounded)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x) :
    a * p 1 l T x + b * p 1 l T' x ≤ p 1 l (T.scale a + T'.scale b) x
  rescale {c : ℝ} (hc : 0 < c) (l) {T : Score P.L} (hT : T.Bounded) (x) :
    c * p c l T x = p 1 l (T.scale c) x
  D : ℝ → Legs C P.L → Degree W.K
  formula {c : ℝ} (hc : 0 < c) (G : Legs C P.L) (x) :
    D c G x =
      ↑(C.θ * p c none (G.X none) x + C.r * 𝔼 i, p c (some i) (G.X (some i)) x)
        - ↑(C.r * C.θ / c) * h x

def Probe.box (P : Probe C) : Set ℝ := Set.Icc (-(P.b + 1)) (P.b + 1)

variable {P : Probe C}

def Pulse.Good {W : Lens C} (S : Pulse P W) : Prop :=
  ∀ c > 0, W.v₂ P ≤
    2 * (∫ z in P.box, (S.D c P.legs).profit z + min z 0) + C.r * C.θ * (1 + 2 * C.ε)

/-- An extension by a probe; independence for each leg valuation. -/
structure Advance (P : Probe C) (U W : Lens C) where
  s : Pulse P W
  good : s.Good
  left : RankHom U.K W.K
  rect (l x y) : W.ν l (left x ⊓ s.e y) = U.ν l x * rk y

def Probe.Dynamics (P : Probe.{u} C) : Prop :=
  ∃ s : Set (Lens.{u} C), s.Nonempty ∧ (∀ U ∈ s, U.Mixed) ∧
    ∀ U ∈ s, ∃ W ∈ s, Nonempty (Advance P U W)

def DynamicsTheorem : Prop :=
  ∀ (C : Climate) (P : Probe.{u} C), P.Games → P.Dynamics

def CollisionTheorem : Prop :=
  ∀ (C : Climate) (P : Probe.{u} C), P.Dynamics → P.Collision

theorem packing_of_dynamics (hg : GameTheorem.{u}) (hd : DynamicsTheorem.{u})
    (hc : CollisionTheorem.{u}) : Packing.{u} :=
  packing_of_probe (fun C P h => hc C P (hd C P (hg C P h)))

end OAI.Optimization.Langlands.Thermal
