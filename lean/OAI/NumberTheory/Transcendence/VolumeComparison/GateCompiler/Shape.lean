module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Syntax


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {X Y : Reg ι} {G : Reg ι → Type*} {F : Reg ι → Type*}

namespace Script

/-- Tree shape. Records even the permutation node in the identity script
(but not the information that the permutation is trivial). -/
inductive Shape
  | leaf
  | perm
  | seq (first second : Shape)
  | tensor (a b : Shape)
  | reindex (a : Shape)

/-- Extract the tree shape, erasing dimensions, permutations and gate labels. -/
@[simp] def shape : {X : Reg ι} → Script G X → Shape
  | _, .leaf .. => .leaf
  | _, .perm .. => .perm
  | _, .seq a b => .seq a.shape b.shape
  | _, .tensor a b => .tensor a.shape b.shape
  | _, .reindex _ a => .reindex a.shape

@[simp] def Shape.depth : Shape → ℕ
  | .leaf | .perm => 0
  | .seq a b | .tensor a b => max a.depth b.depth + 1
  | .reindex a => a.depth + 1

@[simp] lemma shape_ident (X : Reg ι) :
    (ident (G := G) X).shape = .perm := rfl

@[simp] lemma depth_shape (s : Script G X) :
    s.shape.depth = s.depth := by
  induction s <;> simp only [shape, Shape.depth, depth, *]

@[simp] lemma shape_map (f : ∀ X, G X → F X) (s : Script G X) :
    (s.map f).shape = s.shape := by
  induction s <;> simp only [map, shape, *]

end Script

namespace Seed

/-- Tree shape including scaled template temperatures and interpolation
fractions. A single shape can work through the cloud limit if these data
are constant through that limit. -/
inductive Shape
  | O
  | ghz (b t : ℝ)
  | flag (b t : ℝ)
  | seg (u : unitInterval) (a c : Shape)
  | tensor (a c : Shape)
  | perm (a : Shape)
  | gate (s : Script.Shape) (a : Shape)

/-- Extract tree shape, reading scalar parameters at the specified index,
and dividing temperatures by k (intended for k > 0). -/
@[simp] def shape_one (k : ℝ) (i : ι) : {X : Reg ι} → Seed G X → Shape
  | _, .O .. => .O
  | _, .ghz _ b t => .ghz (b i / k) (t i / k)
  | _, .flag _ _ b t => .flag (b i / k) (t i / k)
  | _, .seg u x y => .seg (u i) (x.shape_one k i) (y.shape_one k i)
  | _, .tensor x y => .tensor (x.shape_one k i) (y.shape_one k i)
  | _, .perm _ x => .perm (x.shape_one k i)
  | _, .gate s x => .gate s.shape (x.shape_one k i)

/-- Prescribe tree shape at every index. -/
def HasShape (k : ℝ) (a : Shape) (s : Seed G X) : Prop :=
  ∀ i, s.shape_one k i = a

@[simp] def Shape.depth : Shape → ℕ
  | .O | .ghz .. | .flag .. => 0
  | .seg _ a c | .tensor a c => max a.depth c.depth + 1
  | .perm a => a.depth + 1
  | .gate s a => max s.depth a.depth + 1

/-- Nonnegative bound on all template temperatures (in units k). -/
@[simp] def Shape.bound : Shape → ℝ
  | .O => 0
  | .ghz b t | .flag b t => max |b| |t|
  | .seg _ a c | .tensor a c => max a.bound c.bound
  | .perm a | .gate _ a => a.bound

lemma Shape.bound_nonneg (a : Shape) : 0 ≤ a.bound := by
  induction a with
  | O => exact le_rfl
  | ghz b t | flag b t => exact le_max_of_le_left (abs_nonneg b)
  | seg _ _ _ h _ | tensor _ _ h _ => exact le_max_of_le_left h
  | perm _ h | gate _ _ h => exact h

/-- Subsyntax: only GHZ (no flag) templates, with bottom temperature
zero and top temperature nonnegative (in units k). -/
@[simp] def Shape.Grounded : Shape → Prop
  | .O => True
  | .ghz b t => b = 0 ∧ 0 ≤ t
  | .flag .. => False
  | .seg _ a c | .tensor a c => a.Grounded ∧ c.Grounded
  | .perm a | .gate _ a => a.Grounded

@[simp] lemma depth_shape_one (k : ℝ) (i : ι) (s : Seed G X) :
    (s.shape_one k i).depth = s.depth := by
  induction s <;> simp only [shape_one, Shape.depth, Script.depth_shape, depth, *]

@[simp] lemma shape_one_map (k : ℝ) (i : ι) (f : ∀ X, G X → F X)
    (s : Seed G X) :
    (s.map f).shape_one k i = s.shape_one k i := by
  induction s <;> simp only [map, shape_one, Script.shape_map, *]

variable {k B : ℝ} {a c : Shape} {s x : Seed G X} {y : Seed G Y}

@[simp] lemma hasShape_map (f : ∀ X, G X → F X) :
    (s.map f).HasShape k a ↔ s.HasShape k a := by
  simp only [HasShape, shape_one_map]

lemma HasShape.map (h : s.HasShape k a) (f : ∀ X, G X → F X) :
    (s.map f).HasShape k a :=
  (hasShape_map f).mpr h

lemma HasShape.depth_eq [Nonempty ι] (h : s.HasShape k a) :
    s.depth = a.depth := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← h i, depth_shape_one]

/-- Bound temperatures using a bound on the shapes and keeping the
power-dimension condition. -/
lemma Fits.format_of_bound {p : (ι → ℝ) → Prop} {L : ℕ}
    (h : s.Fits L p) (hk : 0 < k) (hb : ∀ i, (s.shape_one k i).bound ≤ B) :
    s.Format L (B * k) := by
  have aux {t : ℝ} (h : |t / k| ≤ B) : |t| ≤ B * k := by
    rw [abs_div, abs_of_pos hk] at h
    exact (div_le_iff₀ hk).mp h
  induction s with
  | O => trivial
  | ghz | flag =>
    simp only [shape_one, Shape.bound, max_le_iff] at hb
    exact ⟨h.1, fun i => aux (hb i).1, fun i => aux (hb i).2⟩
  | seg _ _ _ h₁ h₂ | tensor _ _ h₁ h₂ =>
    simp only [shape_one, Shape.bound, max_le_iff] at hb
    exact ⟨h₁ h.1 fun i => (hb i).1, h₂ h.2 fun i => (hb i).2⟩
  | perm _ _ ih | gate _ _ ih => exact ih h hb

lemma HasShape.format (h : s.HasShape k a) {p : (ι → ℝ) → Prop} {L : ℕ}
    (hk : 0 < k) (hfit : s.Fits L p) :
    s.Format L (a.bound * k) :=
  hfit.format_of_bound hk fun i => le_of_eq (congrArg Shape.bound (h i))

namespace HasShape

lemma unique [Nonempty ι] (h : s.HasShape k a) (h' : s.HasShape k c) :
    a = c := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h i).symm.trans (h' i)

lemma O (X : Reg ι) : (Seed.O (G := G) X).HasShape k .O :=
  fun _ => rfl

lemma ghz (X : Reg ι) (hk : 0 < k) (b t : ℝ) :
    (Seed.ghz (G := G) X (fun _ => k * b) (fun _ => k * t)).HasShape k (.ghz b t) := by
  intro i
  simp only [shape_one, mul_div_cancel_left₀ _ hk.ne']

lemma flag (X : Reg ι) (add : ∀ i, AddCommGroup (X i)) (hk : 0 < k) (b t : ℝ) :
    (Seed.flag (G := G) X add (fun _ => k * b) (fun _ => k * t)).HasShape k (.flag b t) := by
  intro i
  simp only [shape_one, mul_div_cancel_left₀ _ hk.ne']

lemma seg (u : unitInterval) (h : s.HasShape k a) (h' : x.HasShape k c) :
    (Seed.seg (fun _ => u) s x).HasShape k (.seg u a c) := by
  intro i
  rw [shape_one, h i, h' i]

lemma tensor (hx : x.HasShape k a) (hy : y.HasShape k c) :
    (x.tensor y).HasShape k (.tensor a c) := by
  intro i
  rw [shape_one, hx i, hy i]

lemma perm (e : ∀ i, X i ≃ Y i) (h : x.HasShape k a) :
    (x.perm e).HasShape k (.perm a) := by
  intro i
  rw [shape_one, h i]

lemma gate (t : Script G X) (h : x.HasShape k a) :
    (x.gate t).HasShape k (.gate t.shape a) := by
  intro i
  rw [shape_one, h i]

end HasShape

end Seed

end OAI.NumberTheory.Transcendence.VolumeComparison
