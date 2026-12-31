module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Pre.PreRead
public import OAI.NumberTheory.Langlands.LMS.Beacon.Screen
public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler

/-!
# Assembling a transverse stage, scaling and registering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open EN Lab

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {n : I → ℝ}

-- Two elementary facts on resize at zero.
section
variable {B J : LMS C} {k : ℝ} (f : Resize (S := B) 0 k J)

lemma resize_zero (A) : f (0 : B A) = 0 := f.map_center A

lemma resize_ct {A} {x : B A} (h : B.Centered x) : J.Centered (f x) := by
  rw [Centered, ← f.map_mul, f.dist_zero, f.dist_zero,
    Section.zero_apply, Section.zero_apply, mul_pow, h, mul_pow]
  ring
end

variable {L : I → LMS C} {base : I} {q : Signals n L base}
  {K : LabelKit}

/-- Bundle of all stages and scaling. -/
structure Camera (b : Beacon q) (F : SGFun K.groupoid (Row.core C)) (area : ℝ) where
  P : Pre b
  W : P.D.Warm
  E : Engine n W.L
  r : W.Reads E
  S : Stage C n
  k : ℝ
  ruler : E.stage.Ruler k S
  scale : k ^ 2 = area⁻¹
  pos : 0 < area
  tri : b.Triangular F
  dil {A} (x : E.G A) {t : ℝ} (ht : 0 ≤ t) :
    ruler.gen (dilate t x) = dilate t (ruler.gen x)
  preserves (i) :
    Rack.Preserves (E.stage.L i) (S.L i) (fun A => A) (fun x => ruler.loc i x)

namespace Camera

variable {b : Beacon q} {F : SGFun K.groupoid (Row.core C)} {area : ℝ}
  (M : Camera b F area)

def needle (A) (t : ℝ) : M.S.G A := M.ruler.gen (M.r.point A t)

/-- The local map, providing a whole line through the exposed point. -/
def exposeLine (i) {A} (x : L i A) (t : ℝ) : M.S.L i A :=
  M.ruler.loc i (M.W.w (.loc i) x t)

lemma shade (i) (A) (t) :
    M.S.R i (M.needle A t) = M.ruler.loc i (M.W.path (.loc i) A t) := by
  rw [needle, ← M.ruler.solar]
  exact congrArg _ (M.r.at_point ..)

lemma needle_scale (A) (t) {s : ℝ} (hs : 0 ≤ s) :
    dilate s (M.needle A t) = M.needle A (s*t) := by
  rw [needle, needle, ← M.dil _ hs, M.r.scale _ _ hs]

variable [JTheory.{0}]

lemma unit (A) : dist (M.needle A 1) 0 = M.k * dist (M.P.D A) 0 :=
  (M.ruler.gen.dist_zero _).trans (congrArg (M.k * ·) (M.r.norm_one A))

abbrev anchor : M.S.Anchor K where
  reg := F
  D a := M.needle (F.row a)
  zero a := by rw [needle, M.r.zero]; exact resize_zero ..
  centered a t := resize_ct M.ruler.gen (M.r.centered ..)
  d a t := by
    rw [needle, M.ruler.d]
    exact (congrArg (_ * ·) (M.r.d ..)).trans (mul_zero _)
  line p a s t := by
    rw [M.unit, mul_left_comm]
    cases p with
    | gen =>
      rw [M.S.sun_gen, M.S.sun_gen, needle, needle, M.ruler.gen.dist_eq]
      exact congrArg _ (M.r.dist_eq ..)
    | loc i =>
      rw [M.S.sun_loc, M.S.sun_loc, M.shade, M.shade, (M.ruler.loc i).dist_eq]
      exact congrArg _ (M.W.dist_line ..)
  act e t := by
    rw [needle, needle, ← M.ruler.gen.map_act]
    exact congrArg _ (M.r.act ..)
  mul a c t := by
    unfold needle
    rw [← M.ruler.gen.map_mul, ← M.ruler.gen.map_act]
    refine congrArg _ ?_
    change M.r.point _ t = M.E.G.act (F.mulIso a c) (M.E.G.mul (M.r.point _ t) (M.r.point _ t))
    rw [← M.r.tensor, M.r.act]
  control {a c} e he t ht := by
    dsimp only
    rw [needle, ← resize_zero M.ruler.gen, ← M.ruler.gen.map_mul, ← M.ruler.gen.map_act,
      ← M.ruler.gen.map_act]
    refine congrArg _ (M.r.fix _ _ (M.P.fix _ _ ?_) _ ht)
    exact fun s hs => M.tri e he hs

end Camera
end OAI.NumberTheory.Langlands.LMS.ScreenProof
