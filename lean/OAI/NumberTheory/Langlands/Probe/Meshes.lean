module

public import OAI.NumberTheory.Langlands.Probe.Model

/-!
# Mesh statements (P4, integer projection)

Uniform finite-probe seams for applications e.g. pairing. Normalize the mesh to
integer steps (shift/rescale before applying as needed). Here `Boxed` means
pointwise cuts on an integer box lift to the category; `Meshes` means the
restriction from the infinite to the integer probe has good partner prices at
sufficiently large height. Tables ask for no explicit rates.

This file contains the statements, not the proofs.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory

variable {ι : Type}

/-- Points of the integer box with given lower corner. -/
def box (d : ι → ℕ) (x : ι → ℤ) : Set (ι → ℤ) :=
  {y | ∀ i, x i ≤ y i ∧ y i ≤ x i + d i}

/-- Integer point cast to reals. -/
def realInt (x : ι → ℤ) : ι → ℝ := fun i => x i

/-- Anchor test for bounds in compact (say) parameter ranges. -/
def Near (z : ι → ℂ) (x : ι → ℤ) (R : ℝ) : Prop :=
  ∀ i, |(z i).re + x i| ≤ R ∧ (z i).im ≤ R

/-- Uniformity table for projection to the integer mesh. -/
structure MeshTable where
  height : ℝ → ℝ
  cost : ℝ → ℝ → ℝ
  height_pos : ∀ ε, 0 < height ε
  cost_pos : ∀ ε R, 0 < cost ε R

variable {C D A : TriCat.{0}}

/-- Pointwise cuts in a box. -/
structure Boxed (d : ι → ℕ) (Δ : (ι → ℤ) → D ⥤ A) : Prop where
  exact (x) : TriCat.Exact (Δ x)
  cuts (x) (P : Cuts A) :
    ∃ Q : Cuts D,
      (∀ p X, Q.High p X ↔ ∀ y ∈ box d x, P.High p ((Δ y).obj X)) ∧
      (∀ p X, Q.Low p X ↔ ∀ y ∈ box d x, P.Low p ((Δ y).obj X))

lemma Boxed.cut {d : ι → ℕ} {Δ : (ι → ℤ) → D ⥤ A}
    (h : Boxed d Δ) (x : ι → ℤ) (P : Cuts A) (p : ℝ) (X : D) :
    ∃ H L, D.ext H X L ∧
      (∀ y ∈ box d x, P.High p ((Δ y).obj H)) ∧
      (∀ y ∈ box d x, P.Low p ((Δ y).obj L)) := by
  obtain ⟨Q, u, l⟩ := h.cuts x P
  obtain ⟨H,L,a,b,c⟩ := Q.exists_cut p X
  exact ⟨H,L,c, (u _ _).mp a, (l _ _).mp b⟩

/-- Exact comparison, with slack in phases. -/
structure MeshMatch (P : Price C) (Q : Price D) (F : C ⥤ D) (ε : ℝ) : Prop where
  exact : TriCat.Exact F
  charge (X) : Q.Z (F.obj X) = P.Z X
  sends : P.Sends Q F ε
  cost (X) : Q.mass (F.obj X) ≤ 2 * P.mass X
  recover (X) : P.mass X ≤ 2 * Q.mass (F.obj X)

variable [Fintype ι]

/-- Price estimates on integer mesh. -/
structure MeshAccuracy (d : ι → ℕ) (Δ : (ι → ℤ) → D ⥤ A)
    (P : Price A) (Q : Price D) (z : ι → ℂ) (ε : ℝ) (cost : ℝ → ℝ) : Prop where
  complete : Q.Complete
  eval_ge {p X} (x) :
    Q.Ge p X → P.Ge (p - right d z (realInt x) - ε) ((Δ x).obj X)
  eval_low {p X} (x) :
    Q.Low p X → P.Low (p + left d z (realInt x) + ε) ((Δ x).obj X)
  eval_mass {x R} (near : Near z x R) (X) : P.mass ((Δ x).obj X) ≤ cost R * Q.mass X
  recover_ge {p X} (x) :
    (∀ y ∈ box d x, P.Ge p ((Δ y).obj X)) → Q.Ge (p - left d z (realInt x) - ε) X
  recover_low {p X} (x) :
    (∀ y ∈ box d x, P.Low p ((Δ y).obj X)) → Q.Low (p + right d z (realInt x) + ε) X
  recover_mass {x R} (near : Near z x R) (X) {e : ℝ} : 0 ≤ e →
    (∀ y ∈ box d x, P.mass ((Δ y).obj X) ≤ e) → Q.mass X ≤ cost R * e

/-- Existence of good partner prices. -/
def Meshes (d : ι → ℕ) (B : MeshTable) (Δ : (ι → ℤ) → D ⥤ A)
    (P : Price A) (V : (ι → ℂ) → Price C) (F : C ⥤ D) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ z : ι → ℂ, (∀ i, B.height ε ≤ (z i).im) →
    ∃ Q, MeshAccuracy d Δ P Q z ε (B.cost ε) ∧ MeshMatch (V z) Q F ε

end OAI.NumberTheory.Langlands.Probe
