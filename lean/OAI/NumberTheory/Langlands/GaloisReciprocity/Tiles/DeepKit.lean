module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage
public import Mathlib.Data.ZMod.Basic

/-!
# Very deep readings (interface to angular synthesis)

Fix Stage `L`, threshold T; use Y torus with denominator n, vector row Z
of J digits with radix N. Accuracy and cost in score units √(J log N).

* `hide`: after a direction-dependent translation of Y in each pixel,
  cool a helper V while keeping the rest (in the new coordinates).
* `read`: heat a reading Z + (direction-dependent row from Y).

Both can have fresh passive factors. In the positive reading we allow
an offset before rounding depending on a small outer factor (for
rotation arguments).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

/-- Vector label. -/
abbrev torus (r n : ℕ) [NeZero n] : Alphabet :=
  .ofFinite (Fin r → ZMod n)

/-- Physical corner. -/
def atPoint {r n : ℕ} (y : Fin r → ZMod n) (j : Fin r) : ℝ :=
  (y j).val / n

/-- Vector shift in the Y-coordinate. -/
def col (n : ℕ) {r : ℕ} (v : Fin r → ℝ) (u : ℝ) (j : Fin r) : ZMod n :=
  (⌊(n:ℝ) * (v j * u)⌋ : ℤ)

/-- Row reading as a shift in the Z-coordinate allowing outer offset. -/
def row (N : ℕ) {r : ℕ} (v y : Fin r → ℝ)
    (θ offset : ℝ) : ZMod N :=
  (⌊(N:ℝ) * θ * (v ⬝ᵥ y) + offset⌋ : ℤ)

variable {M : Mission}

namespace Stage

/-- Port on V keeping `y - v*u`. -/
def hide (V : Alphabet) (n : ℕ) [NeZero n] {r : ℕ} (v : Fin r → ℝ) (u : V → ℝ) :
    Port V (V.prod (torus r n)) where
  get x := x.1
  put x z := (z, (x.2 : Fin r → ZMod n) - col n v (u x.1) + col n v (u z))
  get_put _ _ := rfl
  put_get := by simp
  put_put := by simp

/-- Port reading Z after the row shift. -/
def read (n N : ℕ) [NeZero n] [NeZero N] {r J : ℕ} (v : Fin r → ℝ)
    (θ : Fin J → ℝ) (O : Alphabet) (offset : O → Fin J → ℝ) :
    Port (torus J N) ((torus J N).prod (O.prod (torus r n))) where
  get x j := x.1 j + row N v (atPoint x.2.2) (θ j) (offset x.2.1 j)
  put x z := (fun j => z j - row N v (atPoint x.2.2) (θ j) (offset x.2.1 j), x.2)
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

/-- Band range, at horizon T. -/
structure FitsBand (T : ℝ) (b : Band) : Prop extends b.Good where
  time : |b.t| ≤ T
  mass : |log b.m| ≤ T
  width : exp (-T) ≤ b.w

/-- There is a bounded flag with bounded cost approximating x. -/
def Stub (L : Stage M) (s : Side) (b : Band) (cost range err : ℝ) {A : Alphabet}
    (x : (L.slot s b).Flag A) : Prop :=
  ∃ y : (L.slot s b).Flag A, y.InRange (-range) range ∧
    (L.fee s b).toll range y ≤ ↑cost ∧ dist x y ≤ err

/-- On the extended alphabet the desired pixel reading can be
synthesized with the given budgets. -/
def Synth (L : Stage M) (s : Side) (b : Band) (K : ℕ) (T R : ℝ)
    (N J : ℕ) (spool : Alphabet) {A B : Alphabet}
    (reading : L.pane s b → Port A B) : Prop :=
  let t := if s = .low then -1 else (1 : ℝ)
  let err := K * (√(T / log N) + R⁻¹)
  L.Stub s b (b.cost s K R) R err
    ((L.slot s b).run (.left _ spool)
      ((L.pix s b).paint L.F (fun i => L.tag (reading i) (t / √(J * log N)))))

/-- Depth and radix hypotheses for synthesis with constant K. -/
structure DeepRange (K : ℕ) (T : ℝ) (n N J : ℕ) : Prop where
  ylarge : K * T ≤ log n
  ymax : log n ≤ exp T
  power : ∃ k : ℕ, N = 5 ^ k
  large : K * T ≤ log N
  nonempty : 0 < J
  max : J * log N ≤ exp T

/-- A small-shift negative input. -/
structure Negative (K : ℕ) (T : ℝ) (N J : ℕ) (V : Alphabet) (u : V → ℝ) : Prop where
  size : log (Nat.card V) ≤ 2 * J * log N
  linear : ∃ (digits : V → Fin J → ℤ) (γ : Fin J → ℝ),
    (∀ z j, |(digits z j : ℝ)| ≤ N * exp (-(K:ℝ) * T)) ∧
    (∀ j, N * |γ j| ≤ exp (-(K:ℝ) * T)) ∧
    ∀ z, u z = ∑ j, γ j * digits z j

/-- Cheap winding synthesis, both signs. -/
structure DeepKit (L : Stage M) (K : ℕ) (T : ℝ) : Prop where
  negative (n N J : ℕ) [NeZero n] (h : DeepRange K T n N J)
      (V : Alphabet) (u : V → ℝ) (hn : Negative K T N J V u) :
    ∃ spool, ∀ (b : Band), FitsBand T b → ∀ R ∈ Set.Icc 1 (exp T),
      L.Synth .low b K T R N J spool
        (fun i => hide V n (L.dir .low b M.d i) u)

  positive (n N J : ℕ) [NeZero n] [NeZero N] (h : DeepRange K T n N J) :
    ∃ (O spool : Alphabet), log (Nat.card O) ≤ K*T ∧
      ∀ (θ : Fin J → ℝ), (∀ j, N * |θ j| ≤ n * exp (-(K:ℝ) * T)) →
      ∀ (b : Band), FitsBand T b → ∀ R ∈ Set.Icc 1 (exp T),
      ∃ offset : L.pane .high b → O → Fin J → ℝ,
        L.Synth .high b K T R N J spool
          (fun i => read n N (L.dir .high b M.d i) θ O (offset i))

end Stage

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
