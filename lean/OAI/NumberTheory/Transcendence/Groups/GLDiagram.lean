module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-! # Matrix tensor diagrams

A system of constraints on a family of invertible matrices. Individual
constraints specify that a matrix is one, that a linear map between two
spaces is equivariant, or that a bilinear map is equivariant. Unknowns are
indexed by the vertices of the diagram. This file has the definitions
and basic API; see `GLCompact` for compactness.

Indices: vertices arbitrary type, dimensions (matrix index types) in
`Type`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker

variable {V : Type*}

/-- A system of constraints on matrix variables of dimensions `d`.
We require identity arrows, convenient for restrictions to tuples of
possibly repeated vertices. -/
structure GLDiagram (d : V → Type) (K : Type*) [∀ v, DecidableEq (d v)] [CommRing K] where
  fixed : V → Prop
  arr (v w : V) : Matrix (d w) (d v) K → Prop
  pair (v w u : V) : Matrix (d u) (d v × d w) K → Prop
  identity (v : V) : arr v v 1

/-- An individual constraint. -/
inductive GLRel (d : V → Type) (K : Type*)
  | fix (v : V)
  | arr (v w : V) (f : Matrix (d w) (d v) K)
  | pair (v w u : V) (f : Matrix (d u) (d v × d w) K)

variable {d : V → Type} {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
  [∀ v, DecidableEq (d v)] {α : Type*}

/-- Restrict to a tuple of vertices. -/
def GLDiagram.reindex (D : GLDiagram d K) (v : α → V) :
    GLDiagram (fun i ↦ d (v i)) K where
  fixed i := D.fixed (v i)
  arr i j := D.arr (v i) (v j)
  pair i j k := D.pair (v i) (v j) (v k)
  identity i := D.identity (v i)

/-- Is this constraint imposed? -/
def GLDiagram.required (D : GLDiagram d K) : GLRel d K → Prop
  | .fix v => D.fixed v
  | .arr v w f => D.arr v w f
  | .pair v w u f => D.pair v w u f

variable [∀ v, Fintype (d v)]

/-- Solution(s) in invertible matrices. -/
structure GLDiagram.Holds (D : GLDiagram d K) (σ : K →+* R)
    (g : ∀ v, GL (d v) R) : Prop where
  fixed {v} (h : D.fixed v) : g v = 1
  arr {v w f} (h : D.arr v w f) :
    (g w).val * f.map σ = f.map σ * (g v).val
  pair {v w u f} (h : D.pair v w u f) :
    (g u).val * f.map σ = f.map σ * ((g v).val ⊗ₖ (g w).val)

/-- Satisfaction of one constraint. -/
def GLRel.Holds (r : GLRel d K) (σ : K →+* R) (g : ∀ v, GL (d v) R) : Prop :=
  match r with
  | .fix v => g v = 1
  | .arr v w f => (g w).val * f.map σ = f.map σ * (g v).val
  | .pair v w u f => (g u).val * f.map σ = f.map σ * ((g v).val ⊗ₖ (g w).val)

variable {D : GLDiagram d K} {r : GLRel d K}
  {σ : K →+* R} {g h : ∀ v, GL (d v) R}

lemma GLDiagram.Holds.rel (hg : D.Holds σ g) (hr : D.required r) : r.Holds σ g := by
  cases r with
  | fix v => exact hg.fixed hr
  | arr => exact hg.arr hr
  | pair => exact hg.pair hr

lemma GLDiagram.holds_iff : D.Holds σ g ↔ ∀ r, D.required r → r.Holds σ g := by
  exact ⟨fun hg _ ↦ hg.rel, fun hg ↦
    ⟨fun {v} ↦ hg (.fix v), fun {v w f} ↦ hg (.arr v w f),
      fun {v w u f} ↦ hg (.pair v w u f)⟩⟩

lemma GLDiagram.Holds.reindex (hg : D.Holds σ g) (v : α → V) :
    (D.reindex v).Holds σ (fun i ↦ g (v i)) where
  fixed h := hg.fixed h
  arr h := hg.arr h
  pair h := hg.pair h

namespace GLRel

private lemma comm_inv {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (x : GL m R) (y : GL n R) {A : Matrix m n R} (h : x.val * A = A * y.val) :
    x⁻¹.val * A = A * y⁻¹.val := by
  calc
    _ = x⁻¹.val * ((A * y.val) * y⁻¹.val) := by simp [Matrix.mul_assoc]
    _ = _ := by simp [← h, ← Matrix.mul_assoc]

lemma holds_one : r.Holds σ 1 := by cases r <;> simp [Holds]

lemma Holds.mul (hg : r.Holds σ g) (hh : r.Holds σ h) : r.Holds σ (g * h) := by
  cases r <;> simp only [Holds] at hg hh ⊢
  · rw [Pi.mul_apply, hg, hh, one_mul]
  · simp only [Pi.mul_apply, Units.val_mul]
    rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
  · simp only [Pi.mul_apply, Units.val_mul, mul_kronecker_mul]
    rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]

lemma Holds.inv (hg : r.Holds σ g) : r.Holds σ (g⁻¹) := by
  cases r with
  | fix v => change g v = 1 at hg; simp [Holds, hg]
  | arr v w => exact comm_inv (g w) (g v) hg
  | pair v w u => exact comm_inv (g u) (glTens (g v, g w)) hg

lemma Holds.map (hg : r.Holds σ g) (τ : R →+* S) :
    r.Holds (τ.comp σ) (fun v ↦ GeneralLinearGroup.map τ (g v)) := by
  cases r with
  | fix v => change g v = 1 at hg; simp [Holds, hg]
  | arr v w =>
    simp only [Holds] at hg ⊢
    simpa only [Matrix.map_mul] using! congrArg (fun M ↦ M.map τ) hg
  | pair v w =>
    simp only [Holds] at hg ⊢
    have hk : ((g v).val ⊗ₖ (g w).val).map τ =
        (g v).val.map τ ⊗ₖ (g w).val.map τ :=
      congrArg Units.val (map_glTens ..)
    simpa only [Matrix.map_mul, hk] using! congrArg (fun M ↦ M.map τ) hg

end GLRel

namespace GLDiagram

lemma holds_one : D.Holds σ 1 :=
  holds_iff.mpr fun _ _ ↦ GLRel.holds_one

lemma Holds.mul (hg : D.Holds σ g) (hh : D.Holds σ h) : D.Holds σ (g * h) :=
  holds_iff.mpr fun _ hr ↦ (hg.rel hr).mul (hh.rel hr)

lemma Holds.inv (hg : D.Holds σ g) : D.Holds σ (g⁻¹) :=
  holds_iff.mpr fun _ hr ↦ (hg.rel hr).inv

lemma Holds.map (hg : D.Holds σ g) (τ : R →+* S) :
    D.Holds (τ.comp σ) (fun v ↦ GeneralLinearGroup.map τ (g v)) :=
  holds_iff.mpr fun _ hr ↦ (hg.rel hr).map τ

variable (D σ)

/-- Subgroup of solutions. -/
def group : Subgroup (∀ v, GL (d v) R) where
  carrier := {g | D.Holds σ g}
  one_mem' := holds_one
  mul_mem' := Holds.mul
  inv_mem' := Holds.inv

/-- Its image on a tuple of vertices. -/
def image (v : α → V) : Subgroup (∀ i, GL (d (v i)) R) :=
  (D.group σ).map (MonoidHom.pi fun i ↦ Pi.evalMonoidHom _ (v i))

variable {D σ}

lemma mem_group : g ∈ D.group σ ↔ D.Holds σ g := .rfl

lemma mem_image {v : α → V} {x : ∀ i, GL (d (v i)) R} :
    x ∈ D.image σ v ↔ ∃ g, D.Holds σ g ∧ (fun i ↦ g (v i)) = x := .rfl

lemma Holds.mem_image (hg : D.Holds σ g) (v : α → V) :
    (fun i ↦ g (v i)) ∈ D.image σ v := ⟨g, hg, rfl⟩

lemma image_le_group_reindex (v : α → V) :
    D.image σ v ≤ (D.reindex v).group σ := by
  intro _ hx
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
  exact hg.reindex v

end GLDiagram

end OAI.NumberTheory.Transcendence.Groups
