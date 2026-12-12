module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# Abstract measurements used in CuspComparison

A `Meter` reports displacement under phases
`exp(k * exponent(actual data label, ghost letter))`.
Data may be in an arbitrary state; an independent ghost with any of
the allowed radix-power alphabets starts at the indicated quantum
temperature. All amounts here in §D2 distance units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open MeasureTheory Arena
open scoped unitInterval

/-- Symmetry under negating the frequencies (including multiplicities). -/
def EvenList {Q : Type} (w : Q → ℂ) : Prop :=
  ∃ e : Equiv.Perm Q, ∀ q, w (e q) = -w q

/-- Rank-one exponent. -/
def tone {X Q : Type} (z : X → ℂ) (w : Q → ℂ) : X → Q → ℂ :=
  fun x q => z x * w q

/-- The primitive character exponent on a cyclic register, scaled so
`exp(k * cycl k j x q)` is the character. -/
def cycl {X : Type} {N : ℕ} (k : ℝ) (j : X → ZMod N) (x : X) (q : ZMod N) : ℂ :=
  (2 * Real.pi * Complex.I / k) * ((j x).val * (q.val : ℂ) / N)

variable [Digit]

/-- Reading a statistic hot at u, residual labels cold at l (l ≤ u). -/
def reread (A : Arena) (l u : ℝ) {X S : Type} [Alphabet X]
    (f : X → S) : A X :=
  A.shift (A.read f (u - l)) l

/-- Upper bound on the drift in D2 units. -/
def gauge {X Q : Type} [Alphabet X] [Alphabet Q] (p : X → Q → ℂ) : ℝ :=
  √(2 * (unif X).avg (fun x => (unif Q).avg (fun q => (p x q).re ^ 2)))

/-- Reports, from phase data, the distance moved at the given state.
Ghost state at temperature supplied in first argument. -/
structure Meter (A : Arena) where
  fee {X Q : Type} [Alphabet Q] (u : ℝ) (a : A X) (p : X → Q → ℂ) : ℝ

namespace Meter
variable {A : Arena}

structure Laws [Fold A] (m : Meter A) (k : ℝ) (toll : ℝ → ℝ) : Prop where
  nonneg {X Q : Type} [Alphabet Q]
    (u : ℝ) (a : A X) (p : X → Q → ℂ) : 0 ≤ m.fee u a p
  zero (Q : Type) [Alphabet Q] {X : Type} (u : ℝ) (a : A X) :
    m.fee (Q := Q) u a (fun _ _ => 0) = 0
  neg {X Q : Type} [Alphabet Q] (u : ℝ) (a : A X) (p : X → Q → ℂ) :
    m.fee u a (fun x q => -p x q) = m.fee u a p
  add_le {X Q : Type} [Alphabet Q]
    (u : ℝ) (a : A X) (p p' : X → Q → ℂ) :
    m.fee u a (fun x q => p x q + p' x q) ≤ m.fee u a p + m.fee u a p'
  periodic {X Q : Type} [Alphabet Q] (u : ℝ) (a : A X) {p p' : X → Q → ℂ}
    (h : ∀ x q, Complex.exp (k * p x q) = Complex.exp (k * p' x q)) :
    m.fee u a p = m.fee u a p'
  lip {X Q : Type} [Alphabet Q]
    (u : ℝ) (a b : A X) (p : X → Q → ℂ) :
    m.fee u a p ≤ m.fee u b p + 2 * dist a b
  chord_le {X Q : Type} [Alphabet Q]
    (u v : ℝ) (a b : A X) (p : X → Q → ℂ) (t : I) :
    m.fee ((1 - (t : ℝ)) * u + t * v) (chord a b t) p ≤
      (1 - (t : ℝ)) * m.fee u a p + t * m.fee v b p
  center_le {X Q : Type} [Alphabet Q]
    (u : ℝ) (a : C(Circle, A X)) (p : X → Q → ℂ) :
    m.fee u (wCenter a) p ≤ ∫ z, m.fee u (a z) p ∂circleMeasure
  fee_run {X Y Q : Type} [Alphabet Q]
    (u : ℝ) (e : X ≃ Y) (a : A X) (p : Y → Q → ℂ) :
    m.fee u (run e a) p = m.fee u a (fun x q => p (e x) q)
  perm {X Q R : Type} [Alphabet Q] [Alphabet R]
    (u : ℝ) (a : A X) (e : Q ≃ R) (p : X → R → ℂ) :
    m.fee u a (fun x q => p x (e q)) = m.fee u a p
  pack {X Y Q R : Type} [Alphabet Q] [Alphabet R]
    (u : ℝ) (a : A X) (b : A Y) (p : X → Q → ℂ) (p' : Y → R → ℂ) :
    m.fee (Q := Q × R) u (a ⊠ b) (fun x q => p x.1 q.1 + p' x.2 q.2) ^ 2 =
      m.fee u a p ^ 2 + m.fee u b p' ^ 2
  pack_left {X Y Q : Type} [Alphabet Q]
    (u : ℝ) (a : A X) (b : A Y) (p : X → Q → ℂ) :
    m.fee u (a ⊠ b) (fun x q => p x.1 q) = m.fee u a p
  larger (R : Type) [Alphabet R] {X Q : Type} [Alphabet Q]
    (u : ℝ) (a : A X) (p : X → Q → ℂ) :
    m.fee (Q := Q × R) u a (fun x q => p x q.1) = m.fee u a p
  fee_refold {X Q : Type} [Alphabet Q]
    (u : ℝ) (i : ℕ) (a : A (X × X)) (p : X → Q → ℂ) :
    m.fee u (refold i a) p =
      m.fee (Q := Q × Q) u a (fun x q => p x.1 q.1 + p x.2 q.2) / √2

  read_hot {X S Q : Type} [Alphabet X] [Alphabet Q]
    {l u : ℝ} (h : l ≤ u) (f : X → S)
    (p : X → Q → ℂ) (hp : Refines f p) :
    m.fee u (reread A l u f) p ≤ gauge p
  read_ghost {X S Q T : Type} [Alphabet X] [Alphabet Q]
    (u : ℝ) {l v : ℝ} (h : l ≤ v) (f : X → S) (g : Q → T)
    (p : X → Q → ℂ) (hp : ∀ x, Refines g (p x)) :
    m.fee u (reread A l v f) p ≤
      gauge p + 4 * |u-l| * √(shannon g)
  tiny {d : ℝ} (hd : 1 ≤ d)
    {X S Q : Type} [Alphabet X] [Alphabet Q] {l u : ℝ}
    (h : l ≤ u) (hl : -d ≤ l) (hu : u ≤ d)
    (f : X → S) {z : X → ℂ} {w : Q → ℂ} (sw : EvenList w)
    (hw : ∀ q, ‖w q‖ ≤ d) (hz : ∀ x, ‖z x‖ ≤ Real.exp (-k)) :
    m.fee u (reread A l u f) (tone z w) ≤ toll d
  tame {l u : ℝ} (h : l ≤ u) (d : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {X S Q : Type} [Alphabet X] [Alphabet Q] (f : X → S)
      {z : X → ℂ} {w : Q → ℂ}, EvenList w →
    (∀ q, ‖w q‖ ≤ d) → (∀ x, ‖z x‖ ≤ δ) →
      m.fee u (reread A l u f) (tone z w) ≤ ε
  hol {l u : ℝ} (h : l ≤ u) {X S Q : Type} [Alphabet X] [Alphabet Q]
    (a : C(Circle, A X))
    (ha : ∀ z, ∃ (f g : X → S) (t : I),
      a z = chord (reread A l u f) (reread A l u g) t)
    (p : ℂ → X → ℂ)
    (hp : ∀ x, AnalyticOnNhd ℂ (fun z => p z x) (Metric.closedBall 0 1))
    {w : Q → ℂ} (sw : EvenList w) :
    m.fee u (wCenter a) (tone (p 0) w) ≤
      ∫ z : Circle, m.fee u (a z) (tone (p z) w) ∂circleMeasure
  lower {X Q : Type} [Alphabet Q] {l : ℝ} {a : A X} (ha : Lower l a)
    {d : ℝ} (hd : 0 ≤ d) {z : X → ℂ} {w : Q → ℂ} (sw : EvenList w)
    (hp : ∀ x q, ‖tone z w x q‖ ≤ d) :
    m.fee l a (tone z w) ≤ 4 * d
  transfer {l u : ℝ} (h : l ≤ u) {X : Type} {N : ℕ} [Alphabet (ZMod N)]
    {a : A X} (ha : Lower l a) (j : X → ZMod N) :
    displacement j a (A.anchor (ZMod N) u) ≤ 2 * m.fee u a (cycl k j)

end Meter
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
