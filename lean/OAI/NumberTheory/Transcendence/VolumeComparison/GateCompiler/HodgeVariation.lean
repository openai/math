module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Geodesic

/-!
# Ropes

Simple geodesic syntax. Bare format for bounded prescriptions built by taking
segments only, through the cloud index. Through that index fractions can vary
but not the tree shape; evaluation uses limiting fractions.

Cf. `OAI.NumberTheory.Transcendence.Schanuel.{Recurrence.Tree,Return.BoundaryRotation}` for other trees (including
composition, actions); `Pairing.Term` for similar syntax operations; series credits
in `Syntax`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel CAT Filter
open scoped unitInterval

inductive Rope (ι α : Type*) where
  | leaf (a : α)
  | seg (u : ι → I) (x y : Rope ι α)

namespace Rope

variable {ι α β γ : Type*}

@[simp] def depth : Rope ι α → ℕ
  | .leaf _ => 0
  | .seg _ x y => max x.depth y.depth + 1

@[simp] def All (P : α → Prop) : Rope ι α → Prop
  | .leaf a => P a
  | .seg _ x y => x.All P ∧ y.All P

@[simp] def bind (f : α → Rope ι β) : Rope ι α → Rope ι β
  | .leaf a => f a
  | .seg u x y => .seg u (x.bind f) (y.bind f)

@[simp] def map (f : α → β) : Rope ι α → Rope ι β
  | .leaf a => .leaf (f a)
  | .seg u x y => .seg u (x.map f) (y.map f)

def bi (f : α → β → γ) (x : Rope ι α) (y : Rope ι β) : Rope ι γ :=
  x.bind fun a => y.map (f a)

@[simp] def read {X : Type*} [MetricSpace X] [Space X]
    (U : Ultrafilter ι) (f : α → X) : Rope ι α → X
  | .leaf a => f a
  | .seg u x y => chord (x.read U f) (y.read U f) (limUnder U u)

variable {P Q : α → Prop} {x : Rope ι α}

lemma All.imp (h : x.All P) (k : ∀ a, P a → Q a) : x.All Q := by
  induction x with
  | leaf => exact k _ h
  | seg _ _ _ i j => exact ⟨i h.1, j h.2⟩

lemma All.of_true (k : ∀ a, P a) : x.All P := by
  induction x <;> simp [*]

lemma all_and : x.All (fun a => P a ∧ Q a) ↔ x.All P ∧ x.All Q := by
  induction x with
  | leaf => rfl
  | seg _ _ _ i j => simp only [All, i, j]; exact and_and_and_comm

lemma depth_zero_iff : x.depth = 0 ↔ ∃ a, x = .leaf a := by
  cases x <;> simp

lemma depth_bind {f : α → Rope ι β} {n : ℕ}
    (h : x.All fun a => (f a).depth = n) :
    (x.bind f).depth = x.depth + n := by
  induction x with
  | leaf =>
    simp only [depth, bind, zero_add]
    exact h
  | seg _ _ _ i j =>
    simp only [depth, bind, i h.1, j h.2]
    omega

variable (x) {X : Type*} [MetricSpace X] [Space X] (U : Ultrafilter ι)

@[simp] lemma depth_map (f : α → β) : (x.map f).depth = x.depth := by
  induction x <;> simp [*]

@[simp] lemma depth_bi (f : α → β → γ) (y : Rope ι β) :
    (x.bi f y).depth = x.depth + y.depth :=
  depth_bind (.of_true fun _ => depth_map ..)

@[simp] lemma all_bind (p : β → Prop) (f : α → Rope ι β) :
    (x.bind f).All p ↔ x.All (fun a => (f a).All p) := by
  induction x <;> simp [*]

@[simp] lemma all_map (p : β → Prop) (f : α → β) :
    (x.map f).All p ↔ x.All (fun a => p (f a)) := by
  induction x <;> simp [*]

@[simp] lemma all_bi (p : γ → Prop) (f : α → β → γ) (y : Rope ι β) :
    (x.bi f y).All p ↔ x.All (fun a => y.All fun b => p (f a b)) := by
  simp [bi]

lemma read_bind (f : β → X) (g : α → Rope ι β) :
    (x.bind g).read U f = x.read U (fun a => (g a).read U f) := by
  induction x <;> simp [*]

lemma read_map (f : β → X) (g : α → β) :
    (x.map g).read U f = x.read U (fun a => f (g a)) := by
  induction x <;> simp [*]

variable {Y Z : Type*} [MetricSpace Y] [Space Y] [MetricSpace Z] [Space Z]

lemma read_eq (m : X → Y) (hm : ∀ a b t, m (chord a b t) = chord (m a) (m b) t)
    {f : α → X} {g : α → Y} (h : x.All fun a => g a = m (f a)) :
    x.read U g = m (x.read U f) := by
  induction x with
  | leaf => exact h
  | seg _ _ _ i j => rw [read, read, hm, i h.1, j h.2]

lemma read_bi (m : X → Y → Z)
    (hl : ∀ y a b t, m (chord a b t) y = chord (m a y) (m b y) t)
    (hr : ∀ z a b t, m z (chord a b t) = chord (m z a) (m z b) t)
    (f : α → β → γ) {a : α → X} {b : β → Y} {c : γ → Z}
    (y : Rope ι β)
    (h : x.All fun i => y.All fun j => c (f i j) = m (a i) (b j)) :
    (x.bi f y).read U c = m (x.read U a) (y.read U b) := by
  rw [bi, read_bind]
  refine x.read_eq U (fun v => m v _) (hl _) (h.imp ?_)
  intro i hi
  rw [read_map]
  exact y.read_eq U (m (a i)) (hr _) hi

end Rope
end OAI.NumberTheory.Transcendence.VolumeComparison
