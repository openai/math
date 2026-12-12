module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.Panel
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Trace
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Paired

/-!
# Count and trace outputs

These results are organized as assembly nodes `Pat.Counts` and `Pat.PanelTraces`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

namespace Panel

open Pat
open Arith Arith.Local

variable {p : Primes} {u : ℕ} {J : Type}

/-- One-slot diamond map. -/
abbrev Diamonds (p : Primes) (u : ℕ) (J : Type) (Q : Finset Primes) :=
  ∀ q ∈ Q, (ZMod q)ˣ →* Delta p u J

variable (P : Panel)

/-- Set of potential auxiliary primes. -/
def Fresh (p : Primes) (Q : Finset Primes) : Prop :=
  ∀ q ∈ Q, q ≠ p ∧ P q = .sph

variable (Q : Finset Primes) (a b : Diamonds p u J Q)

abbrev character (χ : DChar p u J) {q : Primes} (c : (ZMod q)ˣ →* Delta p u J) : GLq.XT q :=
  (ιp p).toRingHom.toMonoidHom.comp (χ.comp c)

/-- Change to auxiliary-level diamond tests. -/
def tw (χ : DChar p u J) : Panel :=
  fun q => if h : q ∈ Q then .dia (character χ (a q h)) (character χ (b q h)) else P q

/-- All auxiliary-level packets (varying the character). -/
def twSystems (ρ : Res p) (w : Finset (ℕ × ℕ)) : Set Entry :=
  {e | ∃ χ, e ∈ (P.tw Q a b χ).systems ρ w}

end Panel

namespace Pat

/-- If two panels agree, the residual counts are paired. -/
class Counts : Prop where
  paired {p : Primes} {ρ : Res p} (hρ : ρ.Good) {P P' : Panel} (hP : P.Good p)
    (hP' : P'.Good p) (ha : P.Agree p P') : Paired ρ (P.mult p) (P'.mult p)

/-- Trace assertion on the universal residual tester. -/
class PanelTraces : Prop where
  traces {p : Primes} {ρ : Res p} (hρ : ρ.Good) {P : Panel} (hP : P.Good p) :
    ∀ᶠ F in largeCoeff p, ∃ L : ℕ → ℕ,
      ∀ {Q}, P.Fresh p Q →
      ∀ {u : ℕ} {J : Type} [Finite J] (a b : Panel.Diamonds p u J Q)
        (w : Finset (ℕ × ℕ)),
        Traces F L Q ρ w (fun χ => (P.tw Q a b χ).mult p)

end Pat

namespace Panel

open Pat

variable {p : Primes} {u : ℕ} {J : Type}
variable {P : Panel} {Q : Finset Primes}

theorem Fresh.ne (h : P.Fresh p Q) {q : Primes} (hq : q ∈ Q) : q ≠ p :=
  (h q hq).1

theorem Fresh.notMem (h : P.Fresh p Q) : p ∉ Q := fun hm => h.ne hm rfl

variable (P) (a b : Diamonds p u J Q)

theorem tw_mem (χ) {q} (hq : q ∈ Q) :
    P.tw Q a b χ q = .dia (character χ (a q hq)) (character χ (b q hq)) := dite_eq_left hq

theorem tw_out (χ) {q} (hq : q ∉ Q) :
    P.tw Q a b χ q = P q := dite_eq_right hq

theorem tw_one_mem {q} (hq : q ∈ Q) :
    P.tw Q a b 1 q = .iw := by
  have he : ∀ c : (ZMod q)ˣ →* Delta p u J, character 1 c = 1 := by
    intro c; ext; simp [character]
  rw [tw_mem _ _ _ _ hq, he, he, Probe.dia_one_one]

variable {P}

theorem Tame.tw (h : P.Tame p) (χ) :
    (P.tw Q a b χ).Tame p := by
  constructor
  · have hQ : ∀ᶠ q in cofinite, q ∉ Q := by simp [eventually_cofinite]
    filter_upwards [h.ae,hQ] with q hp hq
    rwa [tw_out _ _ _ _ hq]
  intro q hq
  by_cases hmem : q ∈ Q
  · rw [tw_mem _ _ _ _ hmem]
    simp
  · rw [tw_out _ _ _ _ hmem]
    exact h.good q hq

theorem Good.tw (h : P.Good p) (hf : P.Fresh p Q) (χ) :
    (P.tw Q a b χ).Good p :=
  (h.tame.tw a b χ).full (by rw [tw_out _ _ _ _ hf.notMem]; exact h.tidy)

theorem Basic.tw (h : P.Basic) (χ) :
    (P.tw Q a b χ).Basic := by
  intro q
  by_cases hmem : q ∈ Q
  · rw [tw_mem _ _ _ _ hmem]
    simp
  · rw [tw_out _ _ _ _ hmem]
    exact h q

end Panel
end OAI.NumberTheory.Transcendence.Modularity
