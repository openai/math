module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import OAI.NumberTheory.Langlands.MGL.Size

/-!
# Adelic heights

Ordinary multiplicative affine heights (sup norm at every place). Local factors raised
to the absolute local degree; no global `1/[F : ℚ]` power.

On GL the analogous definition uses both a matrix and its inverse, and uses operator
norm for `rowSize` (so still max over all entries at finite places).
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

/-- Local vector size (sup, with floor one). Intended for finite `ι`. -/
def vecSize {ι K : Type} [SeminormedAddCommGroup K] (x : ι → K) : ℝ :=
  max 1 (⨆ i, ‖x i‖)

/-- Affine vector height (for finite index set). -/
def Adele.vecHeight {ι : Type} (x : ι → Adele F) : ℝ :=
  ∏ᶠ v : Place F, vecSize (fun i ↦ x i v) ^ absDegree v.Comp

/-- Affine height. -/
def Adele.affHeight (x : Adele F) : ℝ :=
  ∏ᶠ v : Place F, (max 1 ‖x v‖) ^ absDegree v.Comp

/-- Two-sided idèle height. -/
def Idele.height (x : Idele F) : ℝ :=
  ∏ᶠ v : Place F, max 1 (max ‖x.val v‖ ‖x⁻¹.val v‖) ^ absDegree v.Comp

namespace MGL

/-- Adelic height on GL. -/
def height (g : MGL n (Adele F)) : ℝ :=
  ∏ᶠ v : Place F, groupSize (eval v g) ^ absDegree v.Comp

/-- Quotient height (still includes the central scaling factor). -/
def qheight (g : MGL n (Adele F)) : ℝ :=
  ⨅ γ : MGL n F, height (rat γ * g)

lemma one_le_height (g : MGL n (Adele F)) : 1 ≤ height g :=
  one_le_finprod fun _ ↦ one_le_pow₀ (one_le_groupSize _)

lemma height_pos (g : MGL n (Adele F)) : 0 < height g :=
  zero_lt_one.trans_le (one_le_height _)

@[simp]
lemma height_inv (g : MGL n (Adele F)) : height g⁻¹ = height g := by
  simp [height]

lemma height_of_mem_adelK {g : MGL n (Adele F)} (h : g ∈ adelK n F) :
    height g = 1 := by
  simp [height, fun v ↦ groupSize_of_mem_maxK (mem_adelK.mp h v)]

@[simp]
lemma height_one : height (1 : MGL n (Adele F)) = 1 :=
  height_of_mem_adelK (adelK _ _).one_mem

lemma one_le_qheight (g : MGL n (Adele F)) : 1 ≤ qheight g :=
  le_ciInf fun _ ↦ one_le_height _

lemma qheight_pos (g : MGL n (Adele F)) : 0 < qheight g :=
  zero_lt_one.trans_le (one_le_qheight _)

lemma qheight_le (g : MGL n (Adele F)) (γ : MGL n F) :
    qheight g ≤ height (rat γ * g) :=
  ciInf_le ⟨1, Set.forall_mem_range.mpr fun _ ↦ one_le_height _⟩ γ

lemma qheight_le_height (g : MGL n (Adele F)) : qheight g ≤ height g := by
  simpa using qheight_le g 1

@[simp]
lemma qheight_rat_mul (γ : MGL n F) (g : MGL n (Adele F)) :
    qheight (rat γ * g) = qheight g := by
  simp only [qheight, ← mul_assoc, ← map_mul]
  exact (Equiv.mulRight γ).iInf_comp (g := fun δ ↦ height (rat δ * g))

end MGL
end OAI.NumberTheory.Langlands
