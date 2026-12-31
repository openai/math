module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointTest.TestOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointBoost
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Compact-set separation by tests

The basic (no jets) case of fc:orb:separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

theorem Point.arrow_tensor (x : Point R) {A B C D : R.C} (f : Mor A B) (g : Mor C D) :
    x.arrow (f ⊗ₐ g) = x.arrow f * x.arrow g := by
  simp only [← x.rk_map_rep]
  rw [← (len _).rk_epic_seq (x.rep.F.mul A C).hom_epic, ← x.rep.F.mul_nat,
    (len _).rk_seq_monic _ (x.rep.F.mul B D).hom_monic, rk_tensor_map]

namespace PointTest

theorem resp_meet (s t : PointTest R) (x : Point R) :
    (s.meet t).resp x = s.resp x * t.resp x := by
  simp only [resp_eq]
  change x.arrow (s.f ⊗ₐ t.f) / R.rk (_ ⊗ₒ _) = _
  rw [x.arrow_tensor, R.rk_tensor, div_mul_div_comm]

/-- Precise booster operations on test responses. -/
def booster (R : Arith) : Booster (PointTest.resp (R := R)) :=
  ⟨meet, join, continuous_resp, nonneg, le_one, resp_meet, resp_join, low, high⟩

/-- Separate ordered-disjoint compact sets, up to any accuracy. -/
theorem exists_resp {K H : Set (Point R)} (hK : IsCompact K) (hH : IsCompact H)
    (h : ∀ x ∈ H, ∀ y ∈ K, ¬ x ≤ y) (ε : ℝ) (he : 0 < ε) :
    ∃ t : PointTest R, (∀ y ∈ K, 1 - ε ≤ t.resp y) ∧ ∀ x ∈ H, t.resp x ≤ ε :=
  (booster R).separate hK hH (fun _ hy _ hx => Point.exists_resp_lt (h _ hx _ hy)) ε he ε he

variable (t : PointTest R)

/-- Replace by range inclusion. -/
@[instance_reducible] def reduce : PointTest R where
  src := Bundle.of t.f.range.obj
  tgt := t.tgt
  f := t.f.range.incl
  pos := t.pos

theorem reduce_monic : t.reduce.f.Monic := t.f.range.incl_monic

theorem via_reduce {a : R.C → ℝ} (r : IsReading a) : t.reduce.via a = t.via a :=
  congrArg (· / a t.tgt.obj) (r.rk_range t.f)

@[simp] theorem resp_reduce (x : Point R) : t.reduce.resp x = t.resp x :=
  t.via_reduce x.read

end PointTest

end OAI.NumberTheory.Langlands.FundamentalCurve
