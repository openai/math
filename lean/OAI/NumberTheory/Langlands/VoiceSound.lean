module

public import OAI.NumberTheory.Langlands.Voice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound
import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
import OAI.Geometry.Langlands.DisplacementConv
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Laws of the arithmetic Vocal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open ArithmeticIntersections Arith LatticeModifications EN ProbabilityTheory

variable {R : Arith} [HaveSys] {v : R.Place} [v.Central] [SlopeTensor R]
variable [GenericKit.{0}]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (s : SkySample v C)

namespace LatticeModifications.SkySample

open Geometry.Langlands

/-- The LMS point in its formal cell. -/
abbrev image {A} (x : s.e.system A) := (s.rows.row A).asCell (s.emb x)

variable {A B Z : Row R.B}

lemma image_act (i : A.Iso B) (x : s.e.system A) :
    (s.image (s.e.system.act i x)).val =
      CForm.reframe ((gen C).iso (s.rows.rowIso i).toIsoA) (s.image x).val := by
  unfold image
  rw [s.emb.map_act]
  exact Row.val_asCell_act (s.rows.rowIso i) (s.emb x)

abbrev zip (i : (A*B).Iso Z) :=
  (s.rows.mulIso A B).trans (s.rows.rowIso i)

lemma image_product (i : (A*B).Iso Z) (x : s.e.system A) (y : s.e.system B) :
    (s.image (s.e.system.act i (s.e.system.mul x y))).val =
      CForm.reframe ((gen C).iso (s.zip i).toIsoA)
        (CForm.tensor (s.image x).val (s.image y).val) := by
  have prod : s.emb (s.e.system.act i (s.e.system.mul x y)) =
      (FB.system C).act (s.zip i) ((FB.system C).mul
        (A := s.rows.row A) (B := s.rows.row B) (s.emb x) (s.emb y)) := by
    rw [s.emb.map_act, s.emb.map_mul]
    exact ((FB.system C).act_trans (s.rows.mulIso A B) (s.rows.rowIso i)
      ((FB.system C).mul (s.emb x) (s.emb y))).symm
  unfold image
  rw [prod, Row.val_asCell_act, Row.val_asCell_mul]

lemma image_zero (A) : s.image (0 : s.e.system A) = 0 := by
  rw [image, s.emb.map_zero]
  exact Row.asCell_zero _

lemma image_dist (x y : s.e.system A) (h : A.dim = 1) :
    dist (s.image x) (s.image y) = dist x y := by
  rw [image, image, Row.dist_asCell, s.rows.row_dim, h, Real.sqrt_one, one_mul]
  exact s.emb.dist_map x y

lemma image_displacement (x y : s.e.system A) (h : A.dim = 1) :
    displacement (s.image x) (s.image y) = displacement x y := by
  rw [image, image, Row.displacement_asCell, s.rows.row_dim, h, ENNReal.ofReal_one, one_smul]
  apply displacement_of_gap
  intro t
  exact s.emb.map_shift x t ▸ s.emb.gap_map y (shift x t)

end LatticeModifications.SkySample

namespace ArithmeticIntersections.GLift
variable [NeutralTensor R]
variable {K : LabelKit} {N : Sky K R}

section
variable [LengthComplete R.G]

omit [GenericKit.{0}] [LengthComplete C] [NeutralTensor R] in
lemma singRow_dim (G : GLift N) (t : PosReal) (s : SkySample v C) (A) :
    (G.singRow t s A).dim = 1 :=
  (s.rows.row_dim _).trans ((G.regs t).dim _)

lemma soloRep_length (G : GLift N) (t : PosReal) (s : SkySample v C) (A) :
    len (FG C) ((G.soloRep t s).fiber.wire A) = 1 :=
  (len_gen (G.singRow t s A).obj).trans (G.singRow_dim _ _ _)

lemma vocalAt_draw (G : GLift N) (t : PosReal) (s : SkySample v C) {A}
    (x : State (N.fiber s.e) A) :
    (G.vocalAt t s).draw x = s.image (G.fiber t s.e x) := rfl

lemma vocalAt_cold (G : GLift N) (t : PosReal) (s : SkySample v C) (A) :
    (G.vocalAt t s).draw (0 : State (N.fiber s.e) A) = 0 := by
  rw [vocalAt_draw, Print.map_zero, SkySample.image_zero]
  rfl

lemma vocalAt_gate (G : GLift N) (t : PosReal) (s : SkySample v C) {A B}
    (g : Lab.Gate A B) (x : State (N.fiber s.e) A) :
    ((G.vocalAt t s).draw (push g x)).val =
      CForm.reframe ((G.soloRep t s).fiber.gate g) ((G.vocalAt t s).draw x).val := by
  rw [vocalAt_draw, Print.map_push]
  exact s.image_act _ _

lemma vocalAt_tens (G : GLift N) (t : PosReal) (s : SkySample v C) {A B}
    (x : State (N.fiber s.e) A) (y : State (N.fiber s.e) B) :
    ((G.vocalAt t s).draw (x ⊗ₑ y)).val =
      CForm.reframe ((G.soloRep t s).fiber.tensIso A B)
        (CForm.tensor ((G.vocalAt t s).draw x).val ((G.vocalAt t s).draw y).val) := by
  rw [vocalAt_draw, Print.map_tens, KitRep.fiber_tensIso]
  exact s.image_product _ _ _

lemma vocalAt_dist_sq (G : GLift N) (t : PosReal) (s : SkySample v C) {A}
    (x y : State (N.fiber s.e) A) :
    dist ((G.vocalAt t s).draw x) ((G.vocalAt t s).draw y)^2 = t.val * dist x y ^ 2 := by
  change dist (s.image (G.fiber t s.e x)) (s.image (G.fiber t s.e y))^2 = _
  rw [s.image_dist _ _ ((G.regs t).dim _)]
  exact (G.fiber t s.e).dist_sq ..

end

variable [Coherent R]

lemma vocalAt_disp (G : GLift N) [G.Sound] (t : PosReal) (s : SkySample v C) {A}
    (x y : State (N.fiber s.e) A) :
    displacement ((G.vocalAt t s).draw x) ((G.vocalAt t s).draw y) =
      gaussianReal 0 (t.val * dist x y ^ 2).toNNReal := by
  change displacement (s.image (G.fiber t s.e x)) (s.image (G.fiber t s.e y)) = _
  rw [s.image_displacement _ _ ((G.regs t).dim _)]
  exact G.fiberLaw ..

theorem vocal_good (G : GLift N) [G.Sound] (s : SkySample v C) : (G.vocal s).Good where
  length := G.soloRep_length _ _
  isometry A := by
    refine Isometry.of_dist_eq fun x y => ?_
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simpa using G.vocalAt_dist_sq 1 s x y
  cold := G.vocalAt_cold _ _
  disp x y := by simpa using G.vocalAt_disp 1 s x y
  gate := G.vocalAt_gate _ _
  tens := G.vocalAt_tens _ _

end ArithmeticIntersections.GLift
end OAI.NumberTheory.Langlands
