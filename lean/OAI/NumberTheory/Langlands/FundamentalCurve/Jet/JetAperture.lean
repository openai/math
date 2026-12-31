module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalCorridor
public import OAI.NumberTheory.Langlands.SpCylAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.WindowIso.WindowIsoTensor
import OAI.NumberTheory.Langlands.RankMono.TightGrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle

/-!
# Comparison error through a specialized aperture
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval)
variable (s : Specialization v) (x y : ℝ)
variable (C S : R.Bundle)

local notation "K" S:arg => v.reduce x y (Bundle.obj S)
local notation "W" S:arg => C.obj ⊗ₒ K S
local notation "D" => AF.sub (tLeft C.obj)
local notation "col" => s.spCol x y C
local notation "r" => e.subrank (Place.IsLocal.tensor_left (v.isLocal_reduce x y S.obj) C.obj)
local notation "spT" => s.spTensor x y C S

def aperture (X : Sb (W S)) (Y : C.Cut) (a b : Sb (K S)) : ℝ :=
  (r).corridor X (col S Y) (D a) (D b)

namespace aperture

variable [s.Good]

local notation "L" => AF.sub (tRight S.gen)
local notation "R₀" => AF.sub (tLeft C.gen)
local notation "sp" => s.sp x y (C.tensor S)
local notation "slot" => s.sp x y S

def Aligned (X : (C.tensor S).Cut) (a b : S.Cut) : Prop :=
  grCut (sp (R₀ a)) (sp (R₀ b)) (sp X) = sp (grCut (R₀ a) (R₀ b) X)

theorem aligned_col (Y : C.Cut) {a b} (ab : a ≤ b) :
    Aligned s x y C S (L Y) a b := by
  have h z : sp (L Y) ⊔ sp (R₀ z) = sp (L Y ⊔ R₀ z) := by
    rw [← Sb.tensor_top, ← Sb.top_tensor, s.sp_cross]
  exact (s.spMono x y _).grCut_of_sup ((tLeft C.gen).sub_mono ab) (h _) (h _)

theorem aligned_tensor {X a b} (h : Aligned s x y C S X a b) :
    grCut (D (slot a)) (D (slot b)) (spT X) = spT (grCut (R₀ a) (R₀ b) X) := by
  rw [← WindowIso.cyl, ← WindowIso.cyl]
  unfold Specialization.spTensor
  rw [← show grCut _ _ _ = _ from h]
  rw [grCut,grCut,Mor.push_sup,(tAssoc ..).hom_monic.push_inf]

theorem dx [EvalRank] (X Y) :
    e.dx (spT X) (spT Y) ≤ width x y * dist X Y := by
  rw [Specialization.spTensor,Specialization.spTensor,
    e.dx_monic (v.isLocal_reduce ..) ((v.isLocal_reduce ..).tensor_left _) (tAssoc ..).hom_monic]
  exact e.dx_reduce_le ..

theorem le [EvalRank] {X a b} (ab : a ≤ b) (h : Aligned s x y C S X a b) (Y) :
    aperture e s x y C S (spT X) Y (slot a) (slot b) ≤
      width x y * dist (grCut (R₀ a) (R₀ b) X) (grCut (R₀ a) (R₀ b) (L Y)) := by
  rw [aperture,(r).corridor_grade _ _
      ((tLeft C.obj).sub_mono (s.sp_mono x y S ab)),
    aligned_tensor _ _ _ _ _ h,Specialization.spCol,
    aligned_tensor _ _ _ _ _ (aligned_col _ _ _ _ _ Y ab),e.subrank_dist]
  exact dx ..

variable [SpCylAPI]

theorem col_epic (T : R.Bundle) {f : Mor (K S) (K T)} (hf : f.Epic) (Y) :
    (C.obj ◁ₐ f).push (col S Y) = col T Y := by
  simpa only [AF.sub_top,Mor.push_top,hf.range,inf_top_eq] using
    (SpCylAPI.family s x y C S).natural T f Y ⊤

theorem epic (T : R.Bundle) {f : Mor (K S) (K T)} (hf : f.Epic)
    (X Y a b) :
    aperture e s x y C S X Y (f.pull a) (f.pull b) =
      aperture e s x y C T ((C.obj ◁ₐ f).push X) Y a b := by
  rw [aperture,aperture,(R.exact_left C.obj).sub_pull,(R.exact_left C.obj).sub_pull]
  rw [← col_epic s x y C S T hf]
  exact e.corridor _ _ (C.obj ◁ₐ f) ..

omit [s.Good] [SpCylAPI] in
theorem whole (X Y a) :
    aperture e s x y C S X Y a ⊤ = e.dx (X ⊔ D a) (col S Y ⊔ D a) := by
  rw [aperture, AF.sub_top,(r).corridor_grade _ _ le_top,
    grCut_hi_top,grCut_hi_top,e.subrank_dist]

theorem shift (X Y a b) :
    aperture e s x y C S X Y b ⊤ ≤ aperture e s x y C S X Y a ⊤ + 2 * (C.rank * e.gap a b) := by
  rw [← (SpCylAPI.family s x y C S).col.gap_row,aperture,aperture,
    Subrank.corridor,Subrank.corridor, two_mul,
    ← e.subrank_gap ((v.isLocal_reduce ..).tensor_left _),add_add_add_comm]
  have h (p q) : (r).gap p (q ⊔ D b) ≤ (r).gap p (q ⊔ D a) + (r).gap (D a) (D b) := by
    refine ((r).gap_triangle ..).trans (add_le_add le_rfl ?_)
    rw [sup_comm q (D a),(r).gap_join_drop _ _ le_sup_left]
    exact (r).gap_mono le_rfl le_sup_right
  exact add_le_add (h ..) (h ..)

/-- Duration comparison on a specialized whole quotient. -/
theorem compare (X Y Y' a) :
    (S.rank - rk a) * e.dx (s.sp x y C Y) (s.sp x y C Y') ≤
      aperture e s x y C S X Y (slot a) ⊤ + aperture e s x y C S X Y' (slot a) ⊤ := by
  rw [show S.rank = rk (⊤ : S.Cut) from (Sb.rk_top S.gen).symm, Place.Eval.dx,mul_add,
    ← (SpCylAPI.family s x y C S).col.specialized e _ _ le_top,
    ← (SpCylAPI.family s x y C S).col.specialized e _ _ le_top,s.sp_top]
  change (r).corridor _ _ _ _ ≤ _
  unfold aperture
  rw [AF.sub_top, (r).corridor_grade _ _ le_top, (r).corridor_grade _ _ le_top,
    (r).corridor_grade _ _ le_top,(r).dist_comm (grCut _ _ X)]
  exact (r).dist_triangle ..

end aperture
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
