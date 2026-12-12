module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels

/-!
# Compatibly presented systems

Syntax for the objects and maps in the category of *Arithmetic estimates* §8.
The predicate `Presented` can be used either on a spread at the generic
point, or at finite stages of a construction over some other spread.

`Leaf` omits subquotients from the constructors.
`Listable` gives sum-of-products form.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Matrix

variable {p : ℕ} [Fact p.Prime] {H J : Hall}

namespace Panel

inductive Presented : {n : Type} → [DecidableEq n] → [Fintype n] → Panel p H n → Prop where
  | geo {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n} :
      X.Geo → Presented X
  | tate (i : ℤ) : Presented (Panel.tate p H i)
  | tensor {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      Presented X → Presented Y → Presented (X.tensor Y)
  | sum {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      Presented X → Presented Y → Presented (X.sum Y)
  | mono {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m}
      (f : X.Map Y) : f.Mono → Presented Y → Presented X
  | epi {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m}
      (f : X.Map Y) : f.Epi → Presented X → Presented Y

inductive Leaf : {n : Type} → [DecidableEq n] → [Fintype n] → Panel p H n → Prop where
  | geo {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n} :
      X.Geo → Leaf X
  | tate (i : ℤ) : Leaf (Panel.tate p H i)
  | tensor {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      Leaf X → Leaf Y → Leaf (X.tensor Y)
  | sum {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      Leaf X → Leaf Y → Leaf (X.sum Y)

inductive Word : {n : Type} → [DecidableEq n] → [Fintype n] → Panel p H n → Prop where
  | geo {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n} :
      X.Geo → Word X
  | tate (i : ℤ) : Word (Panel.tate p H i)
  | tensor {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      Word X → Word Y → Word (X.tensor Y)

inductive Listable : {n : Type} → [DecidableEq n] → [Fintype n] → Panel p H n → Prop where
  | word {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n} :
      X.Word → Listable X
  | sum {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}
      {m : Type} [DecidableEq m] [Fintype m] {Y : Panel p H m} :
      Listable X → Listable Y → Listable (X.sum Y)

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {X : Panel p H n} {Y : Panel p H m}

lemma Leaf.presented (h : X.Leaf) : X.Presented := by
  induction h with
  | geo h => exact .geo h
  | tate i => exact .tate i
  | tensor _ _ h k => exact .tensor h k
  | sum _ _ h k => exact .sum h k

lemma Word.leaf (h : X.Word) : X.Leaf := by
  induction h with
  | geo h => exact .geo h
  | tate i => exact .tate i
  | tensor _ _ h k => exact .tensor h k

lemma Listable.leaf (h : X.Listable) : X.Leaf := by
  induction h with
  | word h => exact h.leaf
  | sum _ _ h k => exact .sum h k

lemma Presented.sq (h : X.SQ Y) (hy : Y.Presented) : X.Presented := by
  obtain ⟨r,d,t,Z,i,q,hi,hq⟩ := h
  exact .epi q hq (.mono i hi hy)

end Panel

/-- Geometry supplies good systems with base change. -/
class MarkedBaseChange : Prop where
  pull : ∀ {p : ℕ} [Fact p.Prime] {H J : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel p H n}, X.Geo → ∀ f : Pass J H, (X.pull f).Geo

namespace Panel

variable [MarkedBaseChange] {n : Type} [DecidableEq n] [Fintype n] {X : Panel p H n}

lemma Geo.pull (h : X.Geo) (f : Pass J H) : (X.pull f).Geo := MarkedBaseChange.pull h f

lemma Presented.pull (h : X.Presented) (f : Pass J H) : (X.pull f).Presented := by
  induction h with
  | geo h => exact .geo (h.pull f)
  | tate i =>
      simp only [Panel.tate, pull_powers]
      exact .tate i
  | tensor _ _ h k => rw [pull_tensor]; exact .tensor h k
  | sum _ _ h k => rw [pull_sum]; exact .sum h k
  | mono g hg _ h => exact .mono (g.pull f) hg h
  | epi g hg _ h => exact .epi (g.pull f) hg h

lemma Leaf.pull (h : X.Leaf) (f : Pass J H) : (X.pull f).Leaf := by
  induction h with
  | geo h => exact .geo (h.pull f)
  | tate i =>
      simp only [Panel.tate, pull_powers]
      exact .tate i
  | tensor _ _ h k => rw [pull_tensor]; exact .tensor h k
  | sum _ _ h k => rw [pull_sum]; exact .sum h k

lemma Word.pull (h : X.Word) (f : Pass J H) : (X.pull f).Word := by
  induction h with
  | geo h => exact .geo (h.pull f)
  | tate i =>
      simp only [Panel.tate, pull_powers]
      exact .tate i
  | tensor _ _ h k => rw [pull_tensor]; exact .tensor h k

lemma Listable.pull (h : X.Listable) (f : Pass J H) : (X.pull f).Listable := by
  induction h with
  | word h => exact .word (h.pull f)
  | sum _ _ h k => rw [pull_sum]; exact .sum h k

end Panel

class HodgeEstimate : Prop where
  sound : ∀ {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel p H n}, X.Presented → X.Sound

lemma Panel.Presented.sound [HodgeEstimate] {n : Type} [DecidableEq n] [Fintype n]
    {X : Panel p H n} : X.Presented → X.Sound := HodgeEstimate.sound

/-! ## At a generic point -/

/-- Presented object on some desk. Keeps its choice of presentation
stage; refinement (and more generally, identification by a compatible isomorphism)
can be expressed using the morphism predicate. -/
structure Slot (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ)
    (n : Type) [DecidableEq n] [Fintype n] where
  D : Desk K
  P : Panel p D n
  ok : P.Presented

namespace Slot

variable {K : IntermediateField ℚ ℂ}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  (X : Slot p K n) (Y : Slot p K m)

def «on» {D : Desk K} (h : X.D ≤ D) : Panel p D n :=
  X.P.pull (Desk.arrow h)

/-- A morphism in the category, specified by its de Rham matrix at
the generic point. -/
def Map (M : Matrix m n K) : Prop :=
  ∃ (D : Desk K) (h : X.D ≤ D) (k : Y.D ≤ D) (f : (X.on h).Map (Y.on k)), f.dR.map D.val = M

def IsSum (Z : Slot p K (n ⊕ m)) : Prop :=
  ∃ (h : X.D ≤ Z.D) (k : Y.D ≤ Z.D), Z.P = (X.on h).sum (Y.on k)

def IsTensor (Z : Slot p K (n × m)) : Prop :=
  ∃ (h : X.D ≤ Z.D) (k : Y.D ≤ Z.D), Z.P = (X.on h).tensor (Y.on k)

def IsUnit (Z : Slot p K Unit) : Prop := Z.P = Panel.tate p Z.D 0

def matrix (d : Derivation ℚ K K) : Matrix n n K :=
  X.P.matrix X.D.val d

variable {D D' : Desk K}

lemma on_ok [MarkedBaseChange] (h : X.D ≤ D) : (X.on h).Presented := X.ok.pull _

@[simp] lemma on_refl : X.on (le_refl _) = X.P := by
  simp [«on»]

lemma on_trans (h : X.D ≤ D) (k : D ≤ D') :
    X.on (h.trans k) = (X.on h).pull (Desk.arrow k) := by
  rw [«on», Desk.arrow_trans h k, Panel.pull_comp]; rfl

variable {X Y}

lemma IsSum.on {Z : Slot p K (n ⊕ m)} (s : X.IsSum Y Z)
    (hx : X.D ≤ D) (hy : Y.D ≤ D) (hz : Z.D ≤ D) :
    Z.on hz = (X.on hx).sum (Y.on hy) := by
  obtain ⟨h,k,e⟩ := s
  rw [Slot.on, e, Panel.pull_sum, ← on_trans, ← on_trans]

lemma IsTensor.on {Z : Slot p K (n × m)} (s : X.IsTensor Y Z)
    (hx : X.D ≤ D) (hy : Y.D ≤ D) (hz : Z.D ≤ D) :
    Z.on hz = (X.on hx).tensor (Y.on hy) := by
  obtain ⟨h,k,e⟩ := s
  rw [Slot.on, e, Panel.pull_tensor, ← on_trans, ← on_trans]

lemma IsUnit.on {Z : Slot p K Unit} (s : Z.IsUnit) (hz : Z.D ≤ D) :
    Z.on hz = Panel.tate p D 0 := by
  unfold IsUnit at s
  rw [Slot.on, s]; exact Panel.pull_powers _

end Slot
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
