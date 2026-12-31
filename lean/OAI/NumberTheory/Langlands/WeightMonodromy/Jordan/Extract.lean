module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Schedule
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Permit
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits

/-!
# Geometric extraction statements

For Paper 7:

* `TwoExtraction`: core of the Jordan argument. Recurrence improvements
  (a smaller box), proved arithmetically, are transferred from large depth
  back down to medium depth. After imposing all boxes there must still be
  near-full entropy through the original short depth.
* `MixExtraction` and `MixRank`: analogous argument used in the
  two-place comparison for inertia. Here there is no return between
  scales.

Thus `TwoExtraction` gives the mechanism for excluding a Jordan block
(forcing semisimplicity): any box saving from this return that would
reveal a prefix line is forbidden. The same mechanism gives the
integrality and absolute value bound.

These propositions capture just the output needed for applications.
For example, we state existence of *an* orbit satisfying the prefix
entropy bound; what we'll see in the course of proof is actually such a
bound on average with respect to suitable weights. The uniform asymptotic
formulation here is for convenience of applications, not claiming any
effectivity: proofs are via ultrafilters.

We use column/row vertex labels (`Calls`). See `Schedule.lean` for
the schedule data and constraints. Unlike the manuscript we use no
scalar-register augmentation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open Filter NumberField

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {E : Type} [Field E] [NumberField E]
variable {ι : Type} [Fintype ι] {J : Type}

/-- Coordinate mask selecting the given positions. -/
def mask (v : Finset ι) {R : Type} [CommRing R] : ι → R := by
  classical
  exact fun i => if i ∈ v then 1 else 0

section mixed

variable (c : Codec E K) (d : Codec E L)
variable {t s : ℕ}

variable (K L) in
/-- Coefficient word from two places. -/
abbrev Mix (t s : ℕ) := Word K t × Word L s

def Mix.red : (𝓞 E) →+* Mix K L t s := (c.red t).prod (d.red s)

def Mix.pass (u v : Finset ι) : ι → Mix K L t s :=
  fun i => (mask u i, mask v i)

variable {b : Board}

/-- Stage constraints for mixed words. -/
def Mix.Good (u v : Finset ι) (n k h : ℕ) (F : Calls b ι (Mix K L t s)) : Prop :=
  F.Good (red c d) (RingHom.fst _ _) (RingHom.snd _ _)
    (pass u v) (c.base ^ t) (c.base ^ t) n k h v

/-- Desired conclusion on a mixed family. -/
def Mix.Secret (F : Calls b ι (Mix K L t s)) (fam : Family b J) (δ : ℝ) : Prop :=
  ∃ o, Visible (RingHom.fst _ _) δ (F.feasible (red c d) fam o)

/-- Input to rank comparison. Family for each basis index in `A`.
Whenever `x` is feasible, `row` passes a box, after multiplying by
the fixed integer `m`. This must be a small box at both precisions.

* `row` is primitive and active, and occupies prescribed coordinates
  in the two places.
* Place 1: row evaluation factors through a system of coordinates
  `coords`; over those coordinates, the actual coefficients
  (orbit-dependent) form a controlled basis.
* Place 2: through a system `coords'`, without further condition;
  in particular the system (`B`) can have different size.
-/
structure Mix.RankRequest (u v : Finset ι) (n k m : ℕ) (F : Calls b ι (Mix K L t s))
    (A B J : Type) [Fintype A] [Fintype B] where
  fam : A → Family b J
  row (i : A) : b.O (fam i).base → ι → Mix K L t s
  active (i o) : pass u v * row i o = 0
  primitive (i o) : PrimitiveVec (row i o)
  lifts (i o x) : x ∈ F.feasible (red c d) (fam i) o →
    InBox (red c d) (c.base ^ t * Calls.slack n) ((m : Mix K L t s) * (row i o ⬝ᵥ x))
  coords : (ι → Word K t) →ₗ[Word K t] (A → Word K t)
  coords' : (ι → Word L s) →ₗ[Word L s] (B → Word L s)
  surjective : Function.Surjective coords
  surjective' : Function.Surjective coords'
  first : ∃ f, ApproxBasis f k ∧ ∀ i o, ∃ y, Fits k (f i) y ∧
    ∀ w, (Prod.fst ∘ row i o) ⬝ᵥ w = y ⬝ᵥ coords w
  second (i o) : ∃ y, ∀ w, (Prod.snd ∘ row i o) ⬝ᵥ w = y ⬝ᵥ coords' w

end mixed

/-- Mixed-word extraction statement.

`J` is the type of slots in the final constraint family.
`k h` are schedule costs (precision and recovery dimension),
`C` is an upper bound for word depth divided by normalization.
-/
def MixExtraction (perm : Permit) : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {E : Type} [Field E] [NumberField E]
    (c : Codec E K) (d : Codec E L)
    {ι : Type} [Fintype ι] [Nonempty ι] (u v : Finset ι)
    (k h C : ℕ) (J : Type) [Finite J] (δ : ℝ), 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ {t s : ℕ}, t ≤ C * n → s ≤ C * n →
      ∀ {a b : Board} {link : Link a b}, perm n link →
        ∀ (F : Calls a ι (Mix K L t s)), Mix.Good c d u v n k h F →
          ∀ fam : Family a J, Mix.Secret c d F fam (δ * n)

/-- Rank comparison via mixed words with places of matched width. -/
def MixRank (perm : Permit) : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {E : Type} [Field E] [NumberField E]
    (c : Codec E K) (d : Codec E L)
    {ι : Type} [Fintype ι] [Nonempty ι] (u v : Finset ι)
    (k h C : ℕ) (A B J : Type) [Fintype A] [Fintype B] [Finite J] (m : ℕ), 0 < m →
    ∀ᶠ n : ℕ in atTop, ∀ {t s : ℕ}, t ≤ C * n → s ≤ C * n → n ≤ C * t →
      c.base ^ t ≤ C * d.base ^ s → d.base ^ s ≤ C * c.base ^ t →
      ∀ {a b : Board} {link : Link a b}, perm n link →
        ∀ (F : Calls a ι (Mix K L t s)), Mix.Good c d u v n k h F →
          Mix.RankRequest c d u v n k m F A B J → Fintype.card A ≤ Fintype.card B

section two

namespace Two

variable {a b : Board} {t s l : ℕ}
variable (c : Codec E K) (v : Finset ι)

/-- Single-place inputs with low-through-high prefix depths `t`, `s`
(both through full depth `l`). -/
def GoodStage (ht : t ≤ l) (_ : s ≤ l) (n k h : ℕ)
    (F : Calls b ι (Word K l)) : Prop :=
  F.Good (c.red l) (Word.reduce ht).toRingHom
    (Word.reduce (Nat.sub_le l s)).toRingHom
    (mask v) (c.base ^ t) (c.base ^ s) n k h v

/-- Inputs as in `Mix.Good` but adapted to single-place and two scales.
Depths short `t`, small/medium `s`, large `l`. -/
structure Good (ht : t ≤ s) (hs : s ≤ l) (n k h : ℕ) (link : Link a b)
    (F : Calls a ι (Word K s)) (G : Calls b ι (Word K l)) : Prop where
  small : GoodStage c v ht ht n k h F
  large : GoodStage c v (ht.trans hs) hs n k h G
  compatible (i) : ∃ f, link.MatchLow (G.low i) (F.low i) f ∧
    ∀ x, Word.reduce hs ∘ G.col i x = F.col i (f x)

/-- Box that we can impose at small scale thanks to a calculation
at large scale.

* The box is for a row on an orbit of the family at small scale;
  it only touches active coordinates.
* There is matching between base sides, with orbit map `map`.
* On the large side, all feasible vectors **already pass** the box
  after reducing to small scale. By feasibility we mean just the
  box conditions for the projected rows, at the radii specified
  in the calls, within each orbit.
-/
structure Return {J' : Type} (hs : s ≤ l) (link : Link a b)
    (G : Calls b ι (Word K l)) (fam : Family a J) (fam' : Family b J') where
  map : b.O fam'.base → a.O fam.base
  matched : link.MatchLate fam'.base fam.base map
  row : a.O fam.base → ι → Word K s
  active (o) : mask v * row o = 0
  r : ℝ
  nonneg : 0 ≤ r
  lifts (o x) : x ∈ G.feasible (c.red l) fam' o →
    InBox (c.red s) r (row (map o) ⬝ᵥ (Word.reduce hs ∘ x))

end Two

end two

/-- Two-scale extraction statement for Jordan.

We can carry the additional box all the way to the small-scale
secrecy bound, imposing it at the very same orbit as all the
original small-scale boxes.
-/
def TwoExtraction (perm : Permit) : Prop :=
  ∀ {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {E : Type} [Field E] [NumberField E]
    (c : Codec E K)
    {ι : Type} [Fintype ι] [Nonempty ι] (v : Finset ι)
    (k h C : ℕ) (J J' : Type) [Finite J] [Finite J'] (δ : ℝ), 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ {t s l : ℕ} (ht : t ≤ s) (hs : s ≤ l),
      s ≤ C * n → l ≤ C * 2 ^ n →
      ∀ {a b : Board} {link : Link a b}, perm n link →
      ∀ (F : Calls a ι (Word K s)) (G : Calls b ι (Word K l)),
        Two.Good c v ht hs n k h link F G →
      ∀ {fam : Family a J} {fam' : Family b J'}
        (ret : Two.Return c v hs link G fam fam'),
      ∃ o, Visible (Word.reduce ht).toRingHom (δ * n)
        {x ∈ F.feasible (c.red s) fam o | InBox (c.red s) ret.r (ret.row o ⬝ᵥ x)}

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
