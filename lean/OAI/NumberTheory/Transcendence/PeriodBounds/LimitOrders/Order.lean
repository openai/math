module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Basic

/-!
# Macroscopic order, length, swap

*Arithmetic estimates* §D7 statements. Following LimitStates throughout (major reuse:
prior PeriodRelations and port/extensions to PeriodBounds). See project credits
including on ports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitOrders

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter LimitStates
open scoped Alphabet

universe u

section

variable [Digit] [Arena.Facts] {ι : Type u} {B : Batch ι}
variable {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

/-- Abbreviate vanishing of normalized defect.
When talking of arrows `f` is a family of homomorphisms. -/
abbrev Sends (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) : Prop :=
  Obj.defect f a b = 0

/-- Locality under the name Loc to keep specs light on dependencies. -/
abbrev Loc (a b : Obj B X) : Prop :=
  (∃ r : ℝ, Obj.D a b ≤ algebraMap ℝ _ r) ∧ (∃ r : ℝ, Obj.D b a ≤ algebraMap ℝ _ r)

/-- Forward shear displacement squared. -/
def swing (x y : Raw B X) : Ht B.U :=
  B.eval fun i => Arena.displacement id (x i) (y i) ^ 2

def quarterTurn (Z : Type) [AddCommGroup Z] : Equiv.Perm (Z × Z) :=
  (Equiv.prodComm Z Z).trans (Equiv.prodCongr (.refl _) (Equiv.neg Z))

def turn (x y : Raw B X) : Ht B.U :=
  B.eval fun i => dist (run (quarterTurn _) (x i ⊠ y i)) (x i ⊠ y i) ^ 2

variable (B X Y)

/-- Normalization and macroscopic order,
signed swap estimates in squared units. -/
structure Macroscopic : Prop where
  -- Representatives. A sequence satisfying the object conditions
  -- (`Live`) represents an object, namely its `.obj`, by definition of
  -- Shows. And conversely:
  shows (a : Obj B X) : a.rep.Shows a
  band (l u : ℝ) (a : Obj B X) :
    Obj.Band l u a ↔ ∃ x : Raw B X, x.Shows a ∧ x.Caps l u
  all_caps (l u : ℝ) (a : Obj B X) :
    Obj.Band l u a → ∃ x : Raw B X, x.Shows a ∧ ∀ i, Arena.Caps l u (x i)
  common (x : Raw B X) (y : Raw B Y) :
    x.Bounded → y.Bounded → ∃ l u, x.Caps l u ∧ y.Caps l u
  enlarge (x : Raw B X) (l u l' u' : ℝ) :
    x.Caps l u → l' ≤ l → u ≤ u' → x.Caps l' u'
  eventual (x y : Raw B X) (a : Obj B X) :
    x.Shows a → (∀ᶠ i in B.U, x i = y i) → y.Shows a

  -- Well-definedness of values, monotonicity.
  defect (x : Raw B X) (a : Obj B X) (y : Raw B Y) (b : Obj B Y)
      (f : ∀ i, X i →+ Y i) :
    x.Shows a → y.Shows b →
      Raw.defect (fun i => f i) x y = Obj.defect (fun i => f i) a b
  e_nn (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) :
    0 ≤ Obj.defect f a b
  length (x : Raw B X) (a : Obj B X) : x.Shows a → x.length = a.length
  strict : StrictMono (Obj.length (B := B) (X := X))
  diff (a b : Obj B X) : a ≤ b → Obj.D b a = b.length - a.length
  sq (x y : Raw B X) (a b : Obj B X) :
    x.Shows a → y.Shows b → x.sq y = a.sq b
  sq_nn (x y : Raw B X) : 0 ≤ x.sq y

  -- Anchors.
  anchor (t : ℝ) :
    (Raw.anchor B X t).Shows (Obj.anchor B X t) ∧
    (Raw.anchor B X t).Caps t t ∧
    (Obj.anchor B X t).length = algebraMap ℝ _ t * B.mass X

  -- Signed swap.
  turn_eq (i : ι) :
    let d := Equiv.prodComm (X i) (X i)
    let k : Equiv.Perm (X i × X i) := shear id
    quarterTurn (X i) = (k.trans (d.trans (k.symm.trans d))).trans k
  shear_estimate (x y : Raw B X) (l u : ℝ) :
    x.Caps l u → y.Caps l u →
    0 ≤ swing x y ∧ swing x y ≤ algebraMap ℝ _ (2*(u-l)) * Raw.D y x
  turn_estimate (x y : Raw B X) :
    x.sq y ≤ turn x y ∧ turn x y ≤ 5 * (swing x y + swing y x)
  zero (x y : Raw B X) :
    x.Bounded → y.Bounded → x.D y = 0 → y.D x = 0 → x.sq y = 0
  bounded (x y : Raw B X) :
    x.Bounded → y.Bounded →
    (∃ r : ℝ, x.D y ≤ algebraMap ℝ _ r) → (∃ r : ℝ, y.D x ≤ algebraMap ℝ _ r) →
    ∃ r : ℝ, x.sq y ≤ algebraMap ℝ _ r

end

/-- *Arithmetic estimates* §D7 normalization and order. -/
def OrderAndLength : Prop := Arena.Facts ∧
  ∀ [Digit] [Arena.Facts] (ι : Type u) (B : Batch ι)
    (X Y : ι → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)],
  Macroscopic B X Y

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitOrders
