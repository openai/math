module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Measurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BandReadings

/-! # The phase test

The cost argument can work more generally than `x+τy`, in that
the residual may depend arbitrarily on all wires not tested as a *first* wire;
but in the statement we write the actual hypothesis on z.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {α β : Type}

/-- Passing one test (definition in §F5). Set key=id to allow lists
varying arbitrarily over the indices; key=k allows them to vary just
by the scale itself (weaker test). -/
def Pass (U : Filter α) (k : α → ℝ) (key : α → β)
    {A : α → Arena} (m : ∀ i, Meter (A i)) (u : ℝ)
    {X : α → Type} (a : ∀ i, A i (X i)) (z : ∀ i, X i → ℂ) : Prop :=
  ∀ (Q : β → Type) [∀ i, Alphabet (Q i)] (w : ∀ i, Q i → ℂ),
    (∀ i, EvenList (w i)) →
    (∃ D : ℝ, ∀ i q, ‖w i q‖ ≤ D) →
    Tendsto (fun i => (m i).fee u (a i) (tone (z i) (w (key i))) / √(Real.log (k i))) U (𝓝 0)

/-- Asymptotic lower bound via an actual converging minorant. -/
def Floor (U : Filter α) (b : ℝ) (f : α → ℝ) : Prop :=
  ∃ g : α → ℝ, Tendsto g U (𝓝 b) ∧ ∀ᶠ i in U, g i ≤ f i

/-- The two scales are comparable (≍). -/
def Like (U : Filter α) (x y : α → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in U, x i ≤ C * y i ∧ y i ≤ C * x i

variable {ι κ : Type}

/-- Residue requested by the digit corollary. For other wires use the
empty region *at their top*, so the first quotient gets all their digits. -/
def slot (B : DigitBand ι) (lead : κ ↪ ι) (d : ℕ) : DigitBand ι :=
  open scoped Classical in
  fun i => if i ∈ Set.range lead then Region.dark d else .point (B i).hi

/-- Fractional part of one wire's label. -/
def part (p : ι) {B : DigitBand ι} (x : Labels B) : ℂ := ↑(Int.fract (x.xy p))

/-- One test per leader. Every test bounded by D. -/
structure Direct {B : DigitBand ι} (lead : κ ↪ ι) (d : ℕ)
    (D : ℝ) (z : κ → Labels B → ℂ) : Prop where
  room : slot B lead d ≤ B
  bound : ∀ j x, ‖z j x‖ ≤ D
  depends : ∀ (j : κ) (x y : Labels B),
    (∀ i, i ∉ Set.range lead → x i = y i) →
    z j x - part (lead j) x = z j y - part (lead j) y

/-- Tests in F5 (a little flexibility: sufficient digit depth required
only on the first wires, which are assumed all disjoint from all
second wires; needn't assume pairwise disjoint second wires). -/
def Blocks {B : DigitBand ι} (lead : κ ↪ ι) (d : ℕ)
    (C : ℝ) (z : κ → Labels B → ℂ) : Prop :=
  (∀ j, Region.dark d ≤ B (lead j)) ∧
    ∀ j, z j = part (lead j) ∨
      ∃ i, i ∉ Set.range lead ∧ ∃ τ : ℂ, ‖τ‖ ≤ C ∧
      z j = fun x => part (lead j) x + τ * part i x

def slotState {A : Arena} [Finite ι] {B : DigitBand ι}
    (lead : κ ↪ ι) (d : ℕ) (a : A (Labels B)) :
    A (Labels (slot B lead d)) :=
  open scoped Classical in
  if h : slot B lead d ≤ B then DigitBand.crop h a else A.anchor _ 0

/-- Entropy of the digit after flowing, in coordinates (q,q-complement).
Here q is the *whole tuple* complementary to the digit and high
positions on the tested first wires: the fine labels on the first
wires **and** all labels on all other wires. -/
def slotEntropy {A : Arena} [Finite ι] {B : DigitBand ι}
    (lead : κ ↪ ι) (d : ℕ) (a : A (Labels B)) (s : ℝ≥0) : ℝ :=
  open scoped Classical in
  if h : slot B lead d ≤ B then
    entropy (raise s (run (B.cut (slot B lead d).lo).split a))
      (fun x => ((DigitBand.finish h).split x.2).1)
  else 0

/-- The phase lower bound, uniqueness, digit corollary.
Using only key=k tests. -/
def Cost (U : Filter α) (k : α → ℝ)
    {A : α → Arena} (m : ∀ i, Meter (A i)) : Prop :=
  Tendsto k U atTop →
  ∀ (t : Therm)
    {κ : Type} [Finite κ] {ι : α → Type} [∀ i, Finite (ι i)]
    (B : ∀ i, DigitBand (ι i))
    (lead : ∀ i, κ ↪ ι i) (d : α → ℕ) (D : ℝ)
    (z : ∀ i, κ → Labels (B i) → ℂ),
  0 ≤ D →
  Like U k (fun i => (Digit.val:ℝ) ^ d i) →
  (∀ᶠ i in U, Blocks (lead i) (d i) D (z i)) →
  let R := ∀ i, A i (Labels (B i))
  let ok (a : R) :=
    (∀ᶠ i in U, Lower t.l (a i)) ∧
    ∀ j, Pass U k k m t.u a (fun i => z i j)
  let sq (a : R) i :=
    dist (a i) ((B i).step (A i) t 0) ^ 2 / Real.log (k i)
  let goal := (Nat.card κ:ℝ) * t.width ^ 2
  ∀ a, ok a →
    Floor U goal (sq a) ∧
    (∀ b, ok b → Tendsto (sq a) U (𝓝 goal) → Tendsto (sq b) U (𝓝 goal) →
      Tendsto (fun i => dist (a i) (b i) / √(Real.log (k i))) U (𝓝 0)) ∧
    ((∀ᶠ i in U, Upper t.u (a i)) →
      Tendsto (fun i =>
        ((A i).length (slotState (lead i) (d i) (a i)) -
          t.u * Nat.card κ * Real.log ((Digit.val:ℝ) ^ d i)) / Real.log (k i))
        U (𝓝 0)) ∧
    -- The flow claim. Uniform after time T.
    (∃ g : α → ℝ, Tendsto (fun i => g i / Real.log (k i)) U (𝓝 0) ∧
     ∀ᶠ i in U, ∀ s : ℝ≥0,
      let L := Nat.card κ * Real.log ((Digit.val:ℝ) ^ d i)
      slotEntropy (lead i) (d i) ((B i).step (A i) t 0) s = -(t.l * L) ∧
      (t.width ≤ s → slotEntropy (lead i) (d i) (a i) s ≤ -(t.u * L) + g i))

/-- Shifting a reading, also variants after it (§F3). Since we quantify
over all statistics determining z, the moving ray estimate also holds as
stated when a refinement is used to define the ray. Uniform in k. -/
structure Flow {A : Arena} (m : Meter A) : Prop where
  shift {X S Q : Type} [Alphabet X] [Alphabet Q]
    {l : ℝ} {a : A X} (ha : Lower l a) {d : ℝ} (hd : 0 ≤ d)
    {z : X → ℂ} {w : Q → ℂ} (sw : EvenList w)
    (hp : ∀ x q, ‖tone z w x q‖ ≤ d)
    {f : X → S} (hz : Refines f z) (s : ℝ≥0) :
    m.fee (l+s) ((A.readRay f).flow s a) (tone z w) ≤ 4 * d ∧
    m.fee (l+s) a (tone z w) ≤ 4 * d + 2 * s * √(shannon f)
  flow {X S Q : Type} [Alphabet X] [Alphabet Q]
    (u : ℝ) (a : A X) (p : X → Q → ℂ) (f : X → S) (s : ℝ≥0) :
    m.fee u ((A.readRay f).flow s a) p ≤ m.fee u a p
  lower {X S : Type} [Alphabet X]
    {l : ℝ} {a : A X} (ha : Lower l a) (f : X → S) (s : ℝ≥0) :
    Lower l ((A.readRay f).flow s a)

/-- ArithmeticOrbits square modulus on a uniform list. -/
def moment {X : Type} [Alphabet X] (z : X → ℂ) : ℝ :=
  (unif X).avg fun x => ‖z x‖ ^ 2

section
variable {A : α → Arena}

/-- Robustness of passing. -/
def Robust (U : Filter α) (k : α → ℝ) (m : ∀ i, Meter (A i)) : Prop :=
  ∀ {β : Type} (key : α → β) (u : ℝ) {X : α → Type} {a b : ∀ i, A i (X i)} {z : ∀ i, X i → ℂ},
    Tendsto (fun i => dist (a i) (b i) / √(Real.log (k i))) U (𝓝 0) →
    Pass U k key m u a z →
    Pass U k key m u b z

theorem Pass.weaken {U : Filter α} {k : α → ℝ} {m : ∀ i, Meter (A i)}
    {u : ℝ} {X : α → Type} {a : ∀ i, A i (X i)} {z : ∀ i, X i → ℂ}
    {key : α → β}
    (h : Pass U k id m u a z) : Pass U k key m u a z := by
  rintro Q _ w hw ⟨d,bd⟩
  exact h _ (fun i => w (key i)) (fun _ => hw _) ⟨d,fun _ => bd _⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
