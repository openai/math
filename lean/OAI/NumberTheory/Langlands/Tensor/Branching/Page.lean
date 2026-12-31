module

public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Two disjoint pages (two lines through an origin, keeping both copies). -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

abbrev Box (X Y : Type) := WithLp 2 (X × Y)

scoped instance {X Y : Type} [Zero X] [Zero Y] : Zero (Box X Y) := ⟨WithLp.toLp 2 (0,0)⟩

theorem box_sq {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] (x y : Box X Y) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  norm_num
  rw [←Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

structure Frame (X : Type) [PseudoMetricSpace X] [Zero X] [MulAction ℝ X] : Prop where
  smul_zero (t : ℝ) : t • (0:X) = 0
  center (t : ℝ) (x : X) : dist (t • x) 0 = |t| * dist x 0
  ray (s t : ℝ) (x : X) : dist (s • x) (t • x) = |s-t| * dist x 0

theorem Frame.box {X Y : Type} [PseudoMetricSpace X] [Zero X] [MulAction ℝ X]
    [PseudoMetricSpace Y] [Zero Y] [MulAction ℝ Y]
    (h : Frame X) (k : Frame Y) : Frame (Box X Y) where
  smul_zero t := congrArg (WithLp.toLp 2) (Prod.ext (h.smul_zero t) (k.smul_zero t))
  center t x := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [box_sq,mul_pow,box_sq]
    change dist (t • x.fst) 0 ^ 2 + dist (t • x.snd) 0 ^ 2 =
      |t| ^ 2 * (dist x.fst 0 ^ 2 + dist x.snd 0 ^ 2)
    rw [h.center,k.center,mul_pow,mul_pow,mul_add]
  ray s t x := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [box_sq,mul_pow,box_sq]
    change dist (s • x.fst) (t • x.fst) ^ 2 + dist (s • x.snd) (t • x.snd) ^ 2 =
      |s-t| ^ 2 * (dist x.fst 0 ^ 2 + dist x.snd 0 ^ 2)
    rw [h.ray,k.ray,mul_pow,mul_pow,mul_add]

theorem Frame.normed (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Frame E where
  smul_zero t := _root_.smul_zero t
  center t x := by simp [norm_smul]
  ray s t x := by simp [dist_eq_norm,←sub_smul,norm_smul]

@[ext] structure Page where
  which : Bool
  coord : ℝ

namespace Page

instance : Zero Page := ⟨⟨false,0⟩⟩

instance : MulAction ℝ Page where
  smul t x := ⟨x.which,t*x.coord⟩
  one_smul _ := Page.ext rfl (one_mul _)
  mul_smul _ _ _ := Page.ext rfl (mul_assoc ..)

def pair : Page → WithLp 1 (ℝ × ℝ)
  | ⟨false,t⟩ => WithLp.toLp 1 (t,0)
  | ⟨true,t⟩ => WithLp.toLp 1 (0,t)

instance : PseudoMetricSpace Page := PseudoMetricSpace.induced pair inferInstance

theorem dist_eq (x y : Page) :
    dist x y = if x.which = y.which then |x.coord-y.coord| else |x.coord| + |y.coord| := by
  change dist (pair x) (pair y) = _
  rw [WithLp.prod_dist_eq_of_L1]
  rcases x with ⟨_|_,_⟩ <;> rcases y with ⟨_|_,_⟩ <;>
    simp [pair, Real.dist_eq,add_comm]

theorem frame : Frame Page where
  smul_zero t := Page.ext rfl (mul_zero _)
  center t x := by
    rw [dist_eq,dist_eq]
    change (if x.which = false then |t*x.coord-0| else |t*x.coord| + |0|) =
      |t| * (if x.which = false then |x.coord-0| else |x.coord| + |0|)
    simp [abs_mul]
  ray s t x := by
    rw [dist_eq,dist_eq]
    change (if x.which = x.which then |s*x.coord-t*x.coord| else _) =
      |s-t| * (if x.which = false then |x.coord-0| else |x.coord| + |0|)
    simp [←sub_mul,abs_mul]

end Page

abbrev Book (X : Type) := Box X Page

def point {X : Type} (x : X) (b : Bool) (u : ℝ) : Book X :=
  WithLp.toLp 2 (x,⟨b,u⟩)

end OAI.NumberTheory.Langlands.Tensor.Branching
