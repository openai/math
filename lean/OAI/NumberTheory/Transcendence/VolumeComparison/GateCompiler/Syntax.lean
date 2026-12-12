module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.BasisChange


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation PeriodBounds Filter

universe u
variable {ι : Type}

/-- A prescription for a square gate on a register. -/
inductive Script (G : Reg ι → Type u) : Reg ι → Type (max 1 u)
  | leaf {X : Reg ι} (g : G X) : Script G X
  | perm {X : Reg ι} (e : ∀ i, X i ≃ X i) : Script G X
  | seq {X} (first second : Script G X) : Script G X
  | tensor {X Y} (x : Script G X) (y : Script G Y) : Script G (X.prod Y)
  /-- Run the gate on an identified register: conjugate by coordinate permutation. -/
  | reindex {X Y : Reg ι} (e : ∀ i, X i ≃ Y i) (x : Script G X) : Script G Y

/-- A seed expression. Permutations (here and in `Script`) take labels on input
to labels on output. -/
inductive Seed (G : Reg ι → Type u) : Reg ι → Type (max 1 u)
  | O (X : Reg ι) : Seed G X
  /-- Nonnegative template (if reversed limit temperatures, raise top to bottom). -/
  | ghz (X : Reg ι) (b t : ι → ℝ) : Seed G X
  /-- Signed-width template, either order. -/
  | flag (X : Reg ι) (add : ∀ i, AddCommGroup (X i)) (b t : ι → ℝ) : Seed G X
  | seg {X} (u : ι → unitInterval) (x y : Seed G X) : Seed G X
  | tensor {X Y} (x : Seed G X) (y : Seed G Y) : Seed G (X.prod Y)
  | perm {X Y : Reg ι} (e : ∀ i, X i ≃ Y i) (x : Seed G X) : Seed G Y
  | gate {X} (s : Script G X) (x : Seed G X) : Seed G X

/-- Seed and final gate. -/
structure Operand (G : Reg ι → Type*) (F : Reg ι → Type*) (X : Reg ι) where
  seed : Seed G X
  finalGate : Script F X

/-- A (totalized) realization of primitive gates by changes of basis of bounded cost.
Usually only the values on the primitive gates actually used are controlled. -/
abbrev Program (m : ValuedScale ι) (G : Reg ι → Type*) :=
  ∀ X, G X → Mov (X.safe m) (X.safe m)

variable {G : Reg ι → Type*} {F : Reg ι → Type*}
  {G' : Reg ι → Type*} {G'' : Reg ι → Type*} {F' : Reg ι → Type*}
  {X Y : Reg ι} {m : ValuedScale ι}

namespace Script

/-- Identity permutation. -/
def ident (X : Reg ι) : Script G X := .perm fun _ => Equiv.refl _

/-- Maximum path length; both kinds of base gates have depth zero. -/
@[simp] def depth : {X : Reg ι} → Script G X → ℕ
  | _, .leaf .. => 0
  | _, .perm .. => 0
  | _, .seq a b => max a.depth b.depth + 1
  | _, .tensor a b => max a.depth b.depth + 1
  | _, .reindex _ a => a.depth + 1

/-- List of primitive gates used. -/
@[simp] def gates : {X : Reg ι} → Script G X → List (Σ Y, G Y)
  | _, .leaf g => [⟨_, g⟩]
  | _, .perm .. => []
  | _, .seq a b => a.gates ++ b.gates
  | _, .tensor a b => a.gates ++ b.gates
  | _, .reindex _ a => a.gates

/-- Property holds on all primitive gates reached. -/
@[simp] def All (P : ∀ X, G X → Prop) : {X : Reg ι} → Script G X → Prop
  | _, .leaf g => P _ g
  | _, .perm .. => True
  | _, .seq a b => a.All P ∧ b.All P
  | _, .tensor a b => a.All P ∧ b.All P
  | _, .reindex _ a => a.All P

/-- Relabel primitive gates. -/
@[simp] def map (f : ∀ X, G X → G' X) : {X : Reg ι} → Script G X → Script G' X
  | _, .leaf g => .leaf (f _ g)
  | _, .perm e => .perm e
  | _, .seq a b => .seq (a.map f) (b.map f)
  | _, .tensor a b => .tensor (a.map f) (b.map f)
  | _, .reindex e a => .reindex e (a.map f)

/-- Evaluate as change of basis. -/
def eval (σ : Program m G) :
    {X : Reg ι} → Script G X → Mov (X.safe m) (X.safe m)
  | _, .leaf g => σ _ g
  | _, .perm e => .perm e
  | _, .seq a b => .seq (a.eval σ) (b.eval σ)
  | _, .tensor a b => .par (a.eval σ) (b.eval σ)
  | _, .reindex e a => .seq (.seq ((Mov.perm e).inv) (a.eval σ)) (.perm e)

end Script

/-- Through-index register with power dimensions. -/
def Powered (L : ℕ) (X : Reg ι) : Prop :=
  ∀ i, ∃ n : ℕ, Fintype.card (X i) = L ^ n

namespace Seed

@[simp] def depth : {X : Reg ι} → Seed G X → ℕ
  | _, .O .. => 0
  | _, .ghz .. => 0
  | _, .flag .. => 0
  | _, .seg _ x y => max x.depth y.depth + 1
  | _, .tensor x y => max x.depth y.depth + 1
  | _, .perm _ x => x.depth + 1
  | _, .gate s x => max s.depth x.depth + 1

@[simp] def gates : {X : Reg ι} → Seed G X → List (Σ Y, G Y)
  | _, .O .. => []
  | _, .ghz .. => []
  | _, .flag .. => []
  | _, .seg _ x y => x.gates ++ y.gates
  | _, .tensor x y => x.gates ++ y.gates
  | _, .perm _ x => x.gates
  | _, .gate s x => s.gates ++ x.gates

@[simp] def All (P : ∀ X, G X → Prop) : {X : Reg ι} → Seed G X → Prop
  | _, .O .. => True
  | _, .ghz .. => True
  | _, .flag .. => True
  | _, .seg _ x y => x.All P ∧ y.All P
  | _, .tensor x y => x.All P ∧ y.All P
  | _, .perm _ x => x.All P
  | _, .gate s x => s.All P ∧ x.All P

@[simp] def map (f : ∀ X, G X → G' X) : {X : Reg ι} → Seed G X → Seed G' X
  | _, .O X => .O X
  | _, .ghz X b t => .ghz X b t
  | _, .flag X add b t => .flag X add b t
  | _, .seg u x y => .seg u (x.map f) (y.map f)
  | _, .tensor x y => .tensor (x.map f) (y.map f)
  | _, .perm e x => .perm e (x.map f)
  | _, .gate s x => .gate (s.map f) (x.map f)

/-- Power dimensions (on template factors) and temperature predicate. -/
@[simp] def Fits (L : ℕ) (P : (ι → ℝ) → Prop) :
    {X : Reg ι} → Seed G X → Prop
  | _, .O .. => True
  | _, .ghz X b t => Powered L X ∧ P b ∧ P t
  | _, .flag X _ b t => Powered L X ∧ P b ∧ P t
  | _, .seg _ x y => x.Fits L P ∧ y.Fits L P
  | _, .tensor x y => x.Fits L P ∧ y.Fits L P
  | _, .perm _ x => x.Fits L P
  | _, .gate _ x => x.Fits L P

/-- Template factors of power dimensions; absolute bound on temperatures. -/
abbrev Format (L : ℕ) (B : ℝ) (x : Seed G X) :=
  x.Fits L (fun t => ∀ i, |t i| ≤ B)

/-- Variant requiring only eventual absolute bound on the temperatures. -/
abbrev Tepid (l : Filter ι) (L : ℕ) (B : ℝ) (x : Seed G X) :=
  x.Fits L (fun t => ∀ᶠ i in l, |t i| ≤ B)

end Seed

namespace Operand

def depth (x : Operand G F X) := max x.seed.depth x.finalGate.depth

abbrev All (P : ∀ X, G X → Prop) (Q : ∀ X, F X → Prop) (x : Operand G F X) :=
  x.seed.All P ∧ x.finalGate.All Q

abbrev Format (L : ℕ) (B : ℝ) (x : Operand G F X) := x.seed.Format L B

abbrev Tepid (l : Filter ι) (L : ℕ) (B : ℝ) (x : Operand G F X) := x.seed.Tepid l L B

def map (f : ∀ X, G X → G' X) (g : ∀ X, F X → F' X)
    (x : Operand G F X) : Operand G' F' X :=
  ⟨x.seed.map f, x.finalGate.map g⟩

def tensor (x : Operand G F X) (y : Operand G F Y) : Operand G F (X.prod Y) :=
  ⟨x.seed.tensor y.seed, x.finalGate.tensor y.finalGate⟩

def perm (e : ∀ i, X i ≃ Y i) (x : Operand G F X) : Operand G F Y :=
  ⟨x.seed.perm e, x.finalGate.reindex e⟩

end Operand

section
variable {P Q : ∀ X, G X → Prop}

private lemma sum_le_aux {m n a b : ℕ} (ha : a ≤ 2 ^ m) (hb : b ≤ 2 ^ n) :
    a + b ≤ 2 ^ (max m n + 1) := by
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
    (hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

namespace Script

@[simp] lemma depth_ident (X : Reg ι) : (ident (G := G) X).depth = 0 := rfl
@[simp] lemma gates_ident (X : Reg ι) : (ident (G := G) X).gates = [] := rfl
@[simp] lemma all_ident : (ident X).All P := trivial

lemma length_gates_le (s : Script G X) : s.gates.length ≤ 2 ^ s.depth := by
  induction s with
  | leaf | perm => simp
  | seq _ _ h₁ h₂ | tensor _ _ h₁ h₂ =>
    rw [gates, List.length_append]
    exact sum_le_aux h₁ h₂
  | reindex _ _ h => exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

lemma all_iff {s : Script G X} : s.All P ↔ ∀ g ∈ s.gates, P _ g.2 := by
  induction s <;> simp only [All, gates, List.forall_mem_append, *]
  · simp
  · simp

lemma All.imp {s : Script G X} (h : s.All P) (k : ∀ X g, P X g → Q X g) : s.All Q :=
  all_iff.mpr fun g hg => k _ _ (all_iff.mp h g hg)

lemma all_and {s : Script G X} :
    s.All (fun X g => P X g ∧ Q X g) ↔ s.All P ∧ s.All Q := by
  simp only [all_iff, forall_and]

lemma All.of_true {s : Script G X} (h : ∀ X g, P X g) : s.All P :=
  all_iff.mpr fun _ _ => h _ _

@[simp] lemma all_true (s : Script G X) : s.All (fun _ _ => True) := .of_true (by simp)

lemma eventually_all {β : Type*} {p : β → ∀ X, G X → Prop} {l : Filter β}
    {s : Script G X} :
    (∀ᶠ i in l, s.All (p i)) ↔ s.All (fun X g => ∀ᶠ i in l, p i X g) := by
  simp only [all_iff]
  exact Filter.eventually_all_finite s.gates.finite_toSet

variable (f : ∀ X, G X → G' X)

@[simp] lemma depth_map (s : Script G X) : (s.map f).depth = s.depth := by
  induction s <;> simp [*]

@[simp] lemma gates_map (s : Script G X) :
    (s.map f).gates = s.gates.map (fun g => ⟨_, f _ g.2⟩) := by
  induction s <;> simp [*]

@[simp] lemma all_map (p : ∀ X, G' X → Prop) (s : Script G X) :
    (s.map f).All p ↔ s.All (fun _ g => p _ (f _ g)) := by
  induction s <;> simp [*]

@[simp] lemma map_id (s : Script G X) : s.map (fun _ g => g) = s := by
  induction s <;> simp [*]

lemma map_map (k : ∀ X, G' X → G'' X) (s : Script G X) :
    (s.map f).map k = s.map (fun _ g => k _ (f _ g)) := by
  induction s <;> simp [*]

lemma eval_map (σ : Program m G') (s : Script G X) :
    (s.map f).eval σ = s.eval (fun _ g => σ _ (f _ g)) := by
  induction s <;> simp [eval, *]

lemma eval_congr {σ τ : Program m G} {s : Script G X}
    (h : s.All (fun _ g => σ _ g = τ _ g)) :
    s.eval σ = s.eval τ := by
  induction s with
  | leaf => exact h
  | perm => rfl
  | seq _ _ i j | tensor _ _ i j => rw [eval, eval, i h.1, j h.2]
  | reindex _ _ i => rw [eval, eval, i h]

end Script

namespace Seed

lemma length_gates_le (s : Seed G X) : s.gates.length ≤ 2 ^ s.depth := by
  induction s with
  | O | ghz | flag => simp
  | seg _ _ _ h₁ h₂ | tensor _ _ h₁ h₂ =>
    rw [gates, List.length_append]
    exact sum_le_aux h₁ h₂
  | perm _ _ h => exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  | gate s _ h =>
    rw [gates, List.length_append]
    exact sum_le_aux s.length_gates_le h

lemma all_iff {s : Seed G X} : s.All P ↔ ∀ g ∈ s.gates, P _ g.2 := by
  induction s <;> simp only [All, gates, List.forall_mem_append, *]
  · simp
  · simp
  · simp
  · rw [Script.all_iff]

lemma All.imp {s : Seed G X} (h : s.All P) (k : ∀ X g, P X g → Q X g) : s.All Q :=
  all_iff.mpr fun g hg => k _ _ (all_iff.mp h g hg)

lemma all_and {s : Seed G X} :
    s.All (fun X g => P X g ∧ Q X g) ↔ s.All P ∧ s.All Q := by
  simp only [all_iff, forall_and]

lemma All.of_true {s : Seed G X} (h : ∀ X g, P X g) : s.All P :=
  all_iff.mpr fun _ _ => h _ _

@[simp] lemma all_true (s : Seed G X) : s.All (fun _ _ => True) := .of_true (by simp)

lemma eventually_all {β : Type*} {p : β → ∀ X, G X → Prop} {l : Filter β}
    {s : Seed G X} :
    (∀ᶠ i in l, s.All (p i)) ↔ s.All (fun X g => ∀ᶠ i in l, p i X g) := by
  simp only [all_iff]
  exact Filter.eventually_all_finite s.gates.finite_toSet

variable (f : ∀ X, G X → G' X)

@[simp] lemma depth_map (s : Seed G X) : (s.map f).depth = s.depth := by
  induction s <;> simp [*]

@[simp] lemma gates_map (s : Seed G X) :
    (s.map f).gates = s.gates.map (fun g => ⟨_, f _ g.2⟩) := by
  induction s <;> simp [*]

@[simp] lemma all_map (p : ∀ X, G' X → Prop) (s : Seed G X) :
    (s.map f).All p ↔ s.All (fun _ g => p _ (f _ g)) := by
  induction s <;> simp [*]

@[simp] lemma map_id (s : Seed G X) : s.map (fun _ g => g) = s := by
  induction s <;> simp [*]

lemma map_map (k : ∀ X, G' X → G'' X) (s : Seed G X) :
    (s.map f).map k = s.map (fun _ g => k _ (f _ g)) := by
  induction s <;> simp [*, Script.map_map]

variable {s : Seed G X} {L : ℕ} {l : Filter ι} {B B' : ℝ}

lemma Fits.imp {p q : (ι → ℝ) → Prop} (h : s.Fits L p)
    (k : ∀ t, p t → q t) : s.Fits L q := by
  induction s with
  | O => trivial
  | ghz | flag => exact ⟨h.1, k _ h.2.1, k _ h.2.2⟩
  | seg _ _ _ i j | tensor _ _ i j => exact ⟨i h.1, j h.2⟩
  | perm _ _ i | gate _ _ i => exact i h

lemma Format.mono (h : s.Format L B) (hb : B ≤ B') : s.Format L B' :=
  h.imp fun _ h i => (h i).trans hb

lemma Tepid.mono (h : s.Tepid l L B) (hb : B ≤ B') : s.Tepid l L B' :=
  h.imp fun _ h => h.mono fun _ hi => hi.trans hb

lemma Tepid.narrow (h : s.Tepid l L B) {l' : Filter ι} (hl : l' ≤ l) :
    s.Tepid l' L B :=
  h.imp fun _ h => h.filter_mono hl

lemma Format.tepid (h : s.Format L B) : s.Tepid l L B :=
  h.imp fun _ h => .of_forall h

lemma fits_map {p : (ι → ℝ) → Prop} :
    (s.map f).Fits L p ↔ s.Fits L p := by
  induction s <;> simp [*]

lemma Format.map (h : s.Format L B) : (s.map f).Format L B := (fits_map f).mpr h

lemma Tepid.map (h : s.Tepid l L B) : (s.map f).Tepid l L B := (fits_map f).mpr h

end Seed
end

namespace Seed

def temper (B : ℝ) (t : ι → ℝ) : ι → ℝ := fun i => if |t i| ≤ B then t i else 0

lemma abs_temper {B : ℝ} (h : 0 ≤ B) (t : ι → ℝ) (i : ι) : |temper B t i| ≤ B := by
  unfold temper
  split
  · assumption
  · rwa [abs_zero]

/-- Modify any out-of-range temperatures, allowing use of `Format` instead of `Tepid`. -/
def clamp (B : ℝ) : {X : Reg ι} → Seed G X → Seed G X
  | _, .O X => .O X
  | _, .ghz X b t => .ghz X (temper B b) (temper B t)
  | _, .flag X add b t => .flag X add (temper B b) (temper B t)
  | _, .seg u x y => .seg u (x.clamp B) (y.clamp B)
  | _, .tensor x y => .tensor (x.clamp B) (y.clamp B)
  | _, .perm e x => .perm e (x.clamp B)
  | _, .gate s x => .gate s (x.clamp B)

variable {s : Seed G X} {l : Filter ι} {L : ℕ} {B : ℝ}

@[simp] lemma depth_clamp : (s.clamp B).depth = s.depth := by
  induction s <;> simp [clamp, *]

@[simp] lemma gates_clamp : (s.clamp B).gates = s.gates := by
  induction s <;> simp [clamp, *]

@[simp] lemma all_clamp {p : ∀ X, G X → Prop} :
    (s.clamp B).All p ↔ s.All p := by
  rw [all_iff, gates_clamp, all_iff]

lemma Fits.clamp {p : (ι → ℝ) → Prop} (h : s.Fits L p) (hB : 0 ≤ B) :
    (s.clamp B).Format L B := by
  induction s with
  | O => trivial
  | ghz | flag => exact ⟨h.1, abs_temper hB _, abs_temper hB _⟩
  | seg _ _ _ i j | tensor _ _ i j => exact ⟨i h.1, j h.2⟩
  | perm _ _ i | gate _ _ i => exact i h

lemma Tepid.clamp (h : s.Tepid l L B) (hB : 0 ≤ B) : (s.clamp B).Format L B := Fits.clamp h hB

end Seed

namespace Operand

variable (x : Operand G F X) (y : Operand G F Y)

lemma seed_depth_le : x.seed.depth ≤ x.depth := le_max_left ..

lemma finalGate_depth_le : x.finalGate.depth ≤ x.depth := le_max_right ..

@[simp] lemma seed_map (f : ∀ X, G X → G' X) (g : ∀ X, F X → F' X) :
    (x.map f g).seed = x.seed.map f := rfl

@[simp] lemma finalGate_map (f : ∀ X, G X → G' X) (g : ∀ X, F X → F' X) :
    (x.map f g).finalGate = x.finalGate.map g := rfl

@[simp] lemma depth_map (f : ∀ X, G X → G' X) (g : ∀ X, F X → F' X) :
    (x.map f g).depth = x.depth := by
  simp [depth]

@[simp] lemma depth_tensor : (x.tensor y).depth = max x.depth y.depth + 1 := by
  simp only [tensor, depth, Seed.depth, Script.depth]
  omega

@[simp] lemma depth_perm (e : ∀ i, X i ≃ Y i) : (x.perm e).depth = x.depth + 1 := by
  simp only [depth, perm, Seed.depth, Script.depth]
  omega

end Operand

end OAI.NumberTheory.Transcendence.VolumeComparison
