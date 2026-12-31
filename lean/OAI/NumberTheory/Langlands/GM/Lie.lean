module

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Group models (P7): Lie notation via complex exponential.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix NormedSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => Matrix ι ι ℂ

/-- Matrix exponential, as a unit. -/
def uexp (X : A) : Aˣ := (Matrix.isUnit_exp X).unit

/-- Candidate elements of the complex Lie algebra. -/
def Tangent (G : Subgroup (Aˣ)) (X : A) : Prop :=
  ∀ z : ℂ, uexp (z • X) ∈ G

/-- Diagonal tangent elements form a self-centralizing space. -/
def Royal (G : Subgroup (Aˣ)) : Prop :=
  ∀ X, Tangent G X →
    (∀ T, Tangent G T → T.IsDiag → Commute T X) → X.IsDiag

@[simp] lemma val_uexp (X : A) : (uexp X : A) = exp X := rfl
@[simp] lemma uexp_zero : uexp (0 : A) = 1 := Units.ext (exp_zero)

lemma uexp_add {X Y : A} (h : Commute X Y) : uexp (X + Y) = uexp X * uexp Y :=
  Units.ext (Matrix.exp_add_of_commute X Y h)

lemma uexp_neg (X : A) : uexp (-X) = (uexp X)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← uexp_add (Commute.refl X).neg_left, neg_add_cancel, uexp_zero]

lemma uexp_conj (g : Aˣ) (X : A) :
    uexp (g.val * X * g⁻¹.val) = g * uexp X * g⁻¹ :=
  Units.ext (Matrix.exp_units_conj g X)


lemma Tangent.uexp_mem {G : Subgroup (Aˣ)} {X : A} (h : Tangent G X) : uexp X ∈ G := by
  simpa only [one_smul] using h 1

lemma Tangent.smul {G : Subgroup (Aˣ)} {X : A} (h : Tangent G X) (z : ℂ) :
    Tangent G (z • X) := fun t => smul_smul t z X ▸ h (t * z)

lemma Tangent.mono {H G : Subgroup (Aˣ)} {X : A} (h : Tangent H X) (hle : H ≤ G) :
    Tangent G X := fun z => hle (h z)

lemma Tangent.conj_between {H G : Subgroup (Aˣ)} {X : A} (h : Tangent H X)
    {g : Aˣ} (hg : ∀ a ∈ H, g * a * g⁻¹ ∈ G) :
    Tangent G (g.val * X * g⁻¹.val) := by
  intro t
  rw [← smul_mul_assoc, ← mul_smul_comm, uexp_conj]
  exact hg _ (h t)

lemma Tangent.conj {G : Subgroup (Aˣ)} {X : A} (h : Tangent G X) {g : Aˣ} (hg : g ∈ G) :
    Tangent G (g.val * X * g⁻¹.val) :=
  h.conj_between fun _ ha => G.mul_mem (G.mul_mem hg ha) (G.inv_mem hg)
