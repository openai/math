module

public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.CTensor
public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.RankLipScore
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Tensoring velocities

No uniform-rank hypothesis is needed. We compare restrictions and
projections on exact tensor rectangles. Iterating the velocity
characterization on the two cylinders gives the result.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open EBT

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C}

namespace CForm

variable {x y : CForm P} {F : Score2 (Sb P)}

theorem advance_le_of {Q : ℝ → FG C} {i : ∀ t, Mor (Q t) P}
    (hi : ∀ t, (i t).Monic) (he : ∀ t, F.ge t ≤ (i t).range)
    (h : ∀ t, eshift (restrict (hi t) x) t ≤ restrict (hi t) y) :
    advance x F ≤ y := by
  rw [advance_le]
  intro t
  obtain ⟨g,hg⟩ := (hi t).exists_lift (F.ge t).incl (by simpa using he t)
  rw [le_restrict]
  suffices Integral (restrict (F.ge t).incl_monic (eshift x t)) y (g ≫ₐ i t) by rwa [hg] at this
  rw [← integral_restrict (hi t)]
  refine Integral.mono ?_ le_rfl (h t)
  rw [← restrict_eshift, integral_restrict, hg]
  exact integral_restrict_self ..

theorem le_advance_of {Q : ℝ → FG C} {p : ∀ t, Mor P (Q t)}
    (hp : ∀ t, (p t).Epic) (he : ∀ t, (p t).ker ≤ F.gt t)
    (h : ∀ t, project (hp t) y ≤ eshift (project (hp t) x) t) :
    y ≤ advance x F := by
  rw [le_advance]
  intro t
  obtain ⟨g,hg⟩ := (hp t).exists_desc (F.gt t).proj (by simpa using he t)
  rw [project_le]
  suffices Integral y (project (F.gt t).proj_epic (eshift x t)) (p t ≫ₐ g) by rwa [hg] at this
  rw [← integral_project (hp t)]
  refine Integral.mono ?_ (h t) le_rfl
  rw [← project_eshift, integral_project,hg]
  exact integral_project_self ..

end CForm

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace FG

variable (F : Score2 (Sb P)) (G : Score2 (Sb Q))

/-- Cylinder over the left factor. -/
def leftFlag (F : Score2 (Sb P)) (Q : FG C) : Score2 (Sb (P ⊗ₒ Q)) :=
  (rightSlice P Q).mapScore2 F

/-- Cylinder over the right factor. -/
def rightFlag (P : FG C) (G : Score2 (Sb Q)) : Score2 (Sb (P ⊗ₒ Q)) :=
  (leftSlice P Q).mapScore2 G

/-- External product of velocities. If `[TensorMeasured (FG C)]`, definitionally
equal to `Score2.tensor` in `OAI.NumberTheory.Langlands.Score2.SbScore2`. -/
def tensorFlag : Score2 (Sb (P ⊗ₒ Q)) :=
  leftFlag F Q + rightFlag P G

omit [VelocityKit]

theorem ge_leftFlag (Q : FG C) (t : ℝ) :
    (leftFlag F Q).ge t = (tRight Q).sub (F.ge t) :=
  (rightSlice P Q).ge_mapScore ..

theorem gt_leftFlag (Q : FG C) (t : ℝ) :
    (leftFlag F Q).gt t = (tRight Q).sub (F.gt t) :=
  (rightSlice P Q).gt_mapScore ..

theorem ge_rightFlag (P : FG C) (t : ℝ) :
    (rightFlag P G).ge t = (tLeft P).sub (G.ge t) :=
  (leftSlice P Q).ge_mapScore ..

theorem gt_rightFlag (P : FG C) (t : ℝ) :
    (rightFlag P G).gt t = (tLeft P).sub (G.gt t) :=
  (leftSlice P Q).gt_mapScore ..

theorem gt_tensorFlag (t : ℝ) :
    (tensorFlag F G).gt t =
      ⨆ a, ⨆ b, ⨆ (_ : t < a + b), (F.ge a).tensor (G.ge b) := by
  rw [tensorFlag, Score2.toScore_add, Score.gt_add, iSup_prod]
  simp only [ge_leftFlag,ge_rightFlag,Sb.tensor_eq_inf]

theorem tensor_le_ge (a b : ℝ) :
    (F.ge a).tensor (G.ge b) ≤ (tensorFlag F G).ge (a+b) := by
  rw [(tensorFlag F G).ge_eq_iInf_gt]
  refine le_iInf₂ fun t ht ↦ ?_
  rw [gt_tensorFlag]
  exact le_iSup₂_of_le a b (le_iSup_of_le ht le_rfl)

theorem gt_le_ker (a b : ℝ) :
    (tensorFlag F G).gt (a+b) ≤ ((F.gt a).proj ⊗ₐ (G.gt b).proj).ker := by
  rw [gt_tensorFlag]
  refine iSup₂_le fun s t ↦ iSup_le fun h ↦ ?_
  rw [Sb.tensor,Mor.range_le_ker_iff,← tMap_seq]
  have hs : a < s ∨ b < t := by
    contrapose! h
    exact add_le_add h.1 h.2
  rcases hs with hs|ht
  · rw [Mor.le_ker_iff.mp (show F.ge s ≤ (F.gt a).proj.ker by
      rw [Sb.ker_proj]; exact F.ge_le_gt hs)]
    simp
  · rw [Mor.le_ker_iff.mp (show G.ge t ≤ (G.gt b).proj.ker by
      rw [Sb.ker_proj]; exact G.ge_le_gt ht)]
    simp

end FG

namespace CForm
open FG

omit [VelocityKit] in
theorem mono_tensor {x x' : CForm P} {y y' : CForm Q} (hx : x ≤ x') (hy : y ≤ y') :
    tensor x y ≤ tensor x' y' := by
  rw [← integral_aid] at hx hy ⊢
  rw [← tMap_aid]
  exact hx.tensor hy

variable {x : CForm P} {y : CForm Q} {z : CForm (P ⊗ₒ Q)}
variable {F : Score2 (Sb P)} {G : Score2 (Sb Q)}

theorem leftFlag_le
    (h : ∀ t, eshift (restrict ((tRight_exact Q).map_monic (F.ge t).incl_monic) (tensor x y)) t ≤
      restrict ((tRight_exact Q).map_monic (F.ge t).incl_monic) z) :
    advance (tensor x y) (leftFlag F Q) ≤ z :=
  advance_le_of _ (fun t ↦ by rw [ge_leftFlag]; exact le_rfl) h

theorem le_leftFlag
    (h : ∀ t, project ((tRight_exact Q).map_epic (F.gt t).proj_epic) z ≤
      eshift (project ((tRight_exact Q).map_epic (F.gt t).proj_epic) (tensor x y)) t) :
    z ≤ advance (tensor x y) (leftFlag F Q) :=
  le_advance_of _ (fun t ↦ by rw [gt_leftFlag, ← (tRight_exact Q).sub_ker,Sb.ker_proj]) h

theorem advance_leftFlag (x : CForm P) (y : CForm Q) (F : Score2 (Sb P)) :
    advance (tensor x y) (leftFlag F Q) = tensor (advance x F) y := by
  apply le_antisymm
  · apply leftFlag_le
    intro t
    have h := (F.ge t).incl_monic
    rw [← restrict_tensor _ _ h, ← restrict_tensor _ _ h, eshift_tensor_left]
    exact mono_tensor (restrict_advance _ (by simp) _) le_rfl
  · apply le_leftFlag
    intro t
    have h := (F.gt t).proj_epic
    rw [← project_tensor _ _ h, ← project_tensor _ _ h, eshift_tensor_left]
    exact mono_tensor (project_advance _ (by simp) _) le_rfl

theorem rightFlag_le
    (h : ∀ t, eshift (restrict ((tLeft_exact P).map_monic (G.ge t).incl_monic) (tensor x y)) t ≤
      restrict ((tLeft_exact P).map_monic (G.ge t).incl_monic) z) :
    advance (tensor x y) (rightFlag P G) ≤ z :=
  advance_le_of _ (fun t ↦ by rw [ge_rightFlag]; exact le_rfl) h

theorem le_rightFlag
    (h : ∀ t, project ((tLeft_exact P).map_epic (G.gt t).proj_epic) z ≤
      eshift (project ((tLeft_exact P).map_epic (G.gt t).proj_epic) (tensor x y)) t) :
    z ≤ advance (tensor x y) (rightFlag P G) :=
  le_advance_of _ (fun t ↦ by rw [gt_rightFlag, ← (tLeft_exact P).sub_ker,Sb.ker_proj]) h

theorem advance_rightFlag (x : CForm P) (y : CForm Q) (G : Score2 (Sb Q)) :
    advance (tensor x y) (rightFlag P G) = tensor x (advance y G) := by
  apply le_antisymm
  · apply rightFlag_le
    intro t
    have h := (G.ge t).incl_monic
    rw [← tensor_restrict _ _ h, ← tensor_restrict _ _ h, eshift_tensor_right]
    exact mono_tensor le_rfl (restrict_advance _ (by simp) _)
  · apply le_rightFlag
    intro t
    have h := (G.gt t).proj_epic
    rw [← tensor_project _ _ h, ← tensor_project _ _ h, eshift_tensor_right]
    exact mono_tensor le_rfl (project_advance _ (by simp) _)

theorem advance_tensor (x : CForm P) (y : CForm Q) (F : Score2 (Sb P)) (G : Score2 (Sb Q)) :
    advance (tensor x y) (tensorFlag F G) = tensor (advance x F) (advance y G) := by
  rw [← advance_leftFlag]
  symm
  apply le_antisymm
  · apply leftFlag_le
    intro a
    -- Restrict on that cylinder: movement in second factor persists.
    rw [← restrict_tensor _ _ (F.ge a).incl_monic, ← advance_rightFlag, ← advance_eshift,
      eshift_tensor_left]
    apply rightFlag_le
    intro b
    -- Now compare with movement of the joint velocity, on a tensor rectangle.
    rw [← eshift_tensor_left, restrict_eshift, eshift_add, restrict_tensor, restrict_seq, restrict_seq]
    apply restrict_advance
    change ((aid _ ⊗ₐ (G.ge b).incl) ≫ₐ ((F.ge a).incl ⊗ₐ aid _)).range ≤ _
    rw [← tMap_seq,Mor.aid_seq,Mor.seq_aid]
    exact tensor_le_ge F G a b
  · apply le_leftFlag
    intro a
    rw [← project_tensor _ _ (F.gt a).proj_epic, ← advance_rightFlag, ← advance_eshift,
      eshift_tensor_left]
    apply le_rightFlag
    intro b
    rw [← eshift_tensor_left, project_eshift, eshift_add, project_tensor, project_seq, project_seq]
    apply project_advance
    change _ ≤ (((F.gt a).proj ⊗ₐ aid _) ≫ₐ (aid _ ⊗ₐ (G.gt b).proj)).ker
    rw [← tMap_seq,Mor.aid_seq,Mor.seq_aid]
    exact gt_le_ker F G a b

end CForm

omit [VelocityKit] in
theorem FG.tensorFlag_scale (F : Score2 (Sb P)) (G : Score2 (Sb Q)) {t : ℝ} (ht : 0 < t) :
    (tensorFlag F G).scale t = tensorFlag (F.scale t) (G.scale t) := by
  apply Score2.toScore_injective
  simp only [tensorFlag, Score2.toScore_scale, Score2.toScore_add, Score.add_scale]
  congr 1
  · ext s
    simp [Score.ge_scale _ ht, ge_leftFlag]
  · ext s
    simp [Score.ge_scale _ ht, ge_rightFlag]

open CForm FG in
theorem LForm.velocity_ray_tensor {L : LForm P} {M : LForm Q}
    (x : L.Cell) (y : M.Cell) (F : Score2 (Sb P)) (G : Score2 (Sb Q)) (t : ℝ) :
    ((L.tensor M).velocity (tensorFlag F G)).ray (LForm.Cell.tensor x y) t =
      LForm.Cell.tensor ((L.velocity F).ray x t) ((M.velocity G).ray y t) := by
  rcases le_or_gt t 0 with ht|ht
  · simp only [Tits.ray_nonpos _ _ ht]
  apply EBT.Cell.ext
  simp [velocity_ray_val, tensorFlag_scale F G ht, advance_tensor]

end OAI.NumberTheory.Langlands
