module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiagramLists
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.PositivePrimitives

/-!
# Entering the pp compiler

API request for the §5.5 calculation.
Given PP access before specialization to the states along a circle
and PP access after specialization to any center read by a specializing
disk, we ask for a shelf of K recipes. The recipe does not depend
on the world (embeddings, grids etc.) at which read.
See also earlier PP and disk approaches (including OAI.NumberTheory.Transcendence.Schanuel,
IteratedPeriods and PadicSchanuel); project
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags OAI.NumberTheory.Transcendence.Schanuel.CAT HodgeBounds LimitStates Filter
open scoped Alphabet

section
variable [Digit] {J : Type}

/-- A space of worlds. -/
structure Lineup (S : Scale ℕ) (k : LogScale S.U)
    (I : J → Type) (R : ℕ → J → ℕ → Type) (Γ : Type 2) where
  β : Γ → ℕ → ℝ
  arena : Γ → ℕ → Arena
  song : ∀ g i, ℂ → ℝ → BlockStates I (R i) (arena g i)
  t : Therm
  win : t.l < t.u

variable [Arena.Facts]

namespace Lineup

variable {S : Scale ℕ} {k : LogScale S.U}
  {I : J → Type} {R : ℕ → J → ℕ → Type} {Γ : Type 2}
  (L : Lineup S k I R Γ)

def radius (g : Γ) (i : ℕ) : ℝ :=
  k.height i ^ L.β g i

/-- Phase sequences. -/
structure Turn (g : Γ) where
  s : ℕ → ℂ
  θ : ℕ → ℝ
  circle : ∀ᶠ i in S.U, ‖s i‖ = Real.exp (-L.radius g i)

abbrev B (g : Γ) : Batch ℕ := ⟨S, L.arena g⟩

@[implicit_reducible] def C (g : Γ) : LabelOperators S :=
  (L.B g).stratos _ _ L.win

abbrev turning (p : Sigma L.Turn) := L.C p.1

variable [∀ j, Finite (I j)]

/-- Evaluate a song, returning to unshifted cap interval. -/
def raw (j : J) (r : ℕ → Region) (x : ∀ i, R i j (r i).len)
    (p : Sigma L.Turn) : Raw (L.B p.1) (fun i => DigitWindows.CTag (I j) (r i)) :=
  fun i => (L.arena p.1 i).shift (L.song p.1 i (p.2.s i) (p.2.θ i) j (r i) (x i)) L.t.l

/-- Inputs to the compiler before specialization. The seed assumption
includes actual agreement with the macro reading, in all turning worlds. -/
inductive Before : (X : ℕ → Type) →
    [∀ i, Alphabet (X i)] → [∀ i, AddCommGroup (X i)] → [S.Narrow X] →
    (∀ p, (L.turning p).Obj X) → Prop where
| cold {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] :
    Few S X → Before X (fun _ => ⊥)
| hot {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] :
    Few S X → Before X (fun _ => ⊤)
| seed {j : J} {r : ℕ → Region} [S.Brief r]
    (x : ∀ i, R i j (r i).len)
    {a : ∀ p, (L.turning p).Obj (fun i => DigitWindows.CTag (I j) (r i))} :
    (∀ p, (L.raw j r x p).Shows (a p).val) → Before _ a

variable {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]

abbrev Pre (a : ∀ p, (L.turning p).Obj X) : Prop :=
  DigitWindows.PP L.turning L.Before a

/-- Inputs to the compiler after specialization. Macro formulation
of a specializing disk with sample states along the circle read via pre-PP.
Note that it suffices to verify sample correctness on arbitrary phase
sequences. -/
def After : DigitWindows.Palette L.C :=
  fun X _ _ _ b =>
    ∃ a : ∀ p, (L.turning p).Obj X, L.Pre a ∧ ∀ g,
    ∃ c > 0, ∃ Y : ∀ i, ℂ → L.arena g i (X i),
      (∀ i, WHolo (Y i) (specDom (L.radius g i))) ∧
      (∀ i, ∀ s ∈ specDom (L.radius g i), Arena.Caps L.t.l L.t.u (Y i s)) ∧
      (∀ τ : L.Turn g,
        Raw.Shows (fun i => Y i (τ.s i)) (a ⟨g, τ⟩).val) ∧
      (∀ s : ℕ → ℂ, (∀ᶠ i in S.U, ‖s i‖ ≤ Real.exp (-c * k.height i)) →
        Raw.Shows (fun i => Y i (s i)) (b g).val)

abbrev Post (b : ∀ g, (L.C g).Obj X) : Prop :=
  DigitWindows.PP L.C L.After b

variable {L}

/-- A phase-independent pre-expression already passes as post-expression;
e.g. anchors pass. Compare OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc.Basic,
OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Screening (constant disks). -/
lemma after_of_constant {b : ∀ g, (L.C g).Obj X} (h : L.Pre (fun p => b p.1)) :
    L.After X b := by
  refine ⟨_, h, fun g => ?_⟩
  obtain ⟨x, hx, hc⟩ := (b g).property.exists_caps
  exact ⟨1, zero_lt_one, fun i _ => x i,
    fun i => WHolo.const .., fun i _ _ => hc i, fun _ => hx, fun _ _ => hx⟩

variable (L)

/-- Effect of using the compiler for one post-expression.
It suffices to compare worlds whose β-sequence is from the agreed prefix. -/
def Checks (e : ℕ → ℝ) (q : Γ → ℝ) (s : Shelf I R) : Prop :=
  ∀ g g' {bound ix : ℕ → ℕ}, (∀ᶠ i in S.U, ix i < bound i) →
    L.β g = e ∘ ix → L.β g' = e ∘ ix →
    s.Agrees S.U L.t.width k.height bound (L.song g) (L.song g') →
    q g = q g'

end Lineup

end

/-- PP compiler interface. -/
class ExpressionTranslation : Prop where
  compile [Digit] [Arena.Facts] {S : Scale ℕ} {k : LogScale S.U} (tr : S.Trace k)
    {J : Type} {I : J → Type} [∀ j, Finite (I j)]
    {R : ℕ → J → ℕ → Type} {Γ : Type 2} {L : Lineup S k I R Γ}
    {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
    {b : ∀ g, (L.C g).Obj X}
    (hb : L.Post b)
    {f : HodgeBounds.Format} {α : ℝ} (valid : f.Valid α)
    {e : ℕ → ℝ} (range : ∀ n, e n ∈ Set.Icc f.βlo f.βhi) :
    ∃ s : Shelf I R, s.fmt.C = f.C ∧ s.Valid S.U k.height α ∧
      L.Checks e (fun g => (L.C g).size (b g)) s

/-! ## Bounded generator counts for pp

Following the finite rank API in Current.Rank and Tail.Diagram.
-/

variable [Digit] {S : Scale ℕ}
    {X : ℕ → Type} [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    {J : Type}

namespace Few

variable {Y : ℕ → Type} [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]

lemma mono (hx : Few S X) (h : ∀ᶠ i in S.U, AddGroup.rank (Y i) ≤ AddGroup.rank (X i)) :
    Few S Y := by
  obtain ⟨d,hd⟩ := hx
  exact ⟨d, (h.and hd).mono fun _ ht => ht.1.trans ht.2⟩

lemma sub (hx : Few S X) (f : ∀ i, Y i →+ X i) (h : ∀ i, Function.Injective (f i)) :
    Few S Y := hx.mono (.of_forall fun i => CyclicCoordinates.rank_le (f i) (h i))

lemma quot (hx : Few S X) (f : ∀ i, X i →+ Y i) (h : ∀ i, Function.Surjective (f i)) :
    Few S Y := hx.mono (.of_forall fun i => AddGroup.rank_le_of_surjective (f i) (h i))

lemma residue (hx : Few S X) (p : ∀ i, DigitWindows.Pattern (X i) (Y i)) :
    Few S Y := hx.mono (.of_forall fun i => (p i).rank_le)

lemma prod (hx : Few S X) (hy : Few S Y) : Few S (fun i => X i × Y i) := by
  obtain ⟨d,hd⟩ := hx
  obtain ⟨e,he⟩ := hy
  refine ⟨d+e, ?_⟩
  filter_upwards [hd, he] with i hi ki
  rw [CyclicCoordinates.rank_prod]
  exact Nat.add_le_add hi ki

variable [Finite J]

lemma pi {Z : J → ℕ → Type}
    [∀ j i, Alphabet (Z j i)] [∀ j i, AddCommGroup (Z j i)]
    (h : ∀ j, Few S (Z j)) : Few S (fun i => ∀ j, Z j i) := by
  choose d hd using h
  let := Fintype.ofFinite J
  refine ⟨∑ j, d j, ?_⟩
  filter_upwards [eventually_all.mpr hd] with i hi
  rw [CyclicCoordinates.rank_pi]
  exact Finset.sum_le_sum fun j _ => hi j

variable (S)

lemma const (α : Type) [Alphabet α] [AddCommGroup α] : Few S (fun _ => α) :=
  ⟨AddGroup.rank α, .of_forall fun _ => le_rfl⟩

lemma word (K : ℕ → Region) : Few S (fun i => Word (K i)) := by
  refine ⟨AddGroup.rank ℤ, .of_forall fun i => ?_⟩
  exact AddGroup.rank_le_of_surjective (Int.castRingHom _).toAddMonoidHom
    ZMod.intCast_surjective

lemma labels (K : ℕ → DigitBand J) : Few S (fun i => Labels (K i)) :=
  pi (Z := fun j i => Word (K i j)) fun _ => word ..

variable (J) in
lemma tag (K : ℕ → Region) : Few S (fun i => DigitWindows.CTag J (K i)) :=
  labels S (fun i => (K i).all _)

end Few

variable [S.Narrow X]

lemma few_pp {Γ : Type*} {C : Γ → LabelOperators S} {Leaf : DigitWindows.Palette C}
    (hfew : ∀ (Y : ℕ → Type) [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]
      [S.Narrow Y] a, Leaf Y a → Few S Y)
    {a : ∀ g, (C g).Obj X} (ha : DigitWindows.PP C Leaf a) :
    Few S X := by
  obtain ⟨J, Y, b, hb, p, _⟩ := ha
  exact (Few.pi (fun j => hfew _ _ (hb j))).residue p

variable {n : J → Type} [∀ j, Fintype (n j)]

lemma ScalarFaces.few {a : ∀ t : Table S n, t.C.Obj X}
    (ha : ScalarFaces X a) : Few S X := by
  cases ha with
  | cold h => exact h
  | hot h => exact h
  | read => exact Few.tag ..

lemma Expressible.few {a : ∀ t : Table S n, t.C.Obj X}
    (ha : Expressible a) : Few S X :=
  few_pp (fun _ _ _ _ _ => ScalarFaces.few) ha

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
