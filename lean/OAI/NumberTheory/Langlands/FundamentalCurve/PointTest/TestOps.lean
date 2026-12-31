module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Test
import OAI.CategoryTheory.Langlands.TensorRightExactness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Ring

/-!
# Binary test operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

namespace PointTest

open CategoryTheory.Langlands

variable {R : Arith} (s t : PointTest R)

theorem tensor_pos :
    0 < R.rk (s.tgt.tensor t.tgt).obj := by
  change 0 < R.rk (s.tgt.obj ⊗ₒ t.tgt.obj)
  rw [R.rk_tensor]
  exact mul_pos s.pos t.pos

/-- Simultaneous test (AND). -/
@[instance_reducible] def meet : PointTest R where
  src := s.src.tensor t.src
  tgt := s.tgt.tensor t.tgt
  f := s.f ⊗ₐ t.f
  pos := tensor_pos s t

/-- Disjunctive test (OR). -/
@[instance_reducible] def join : PointTest R where
  src := (s.src.tensor t.tgt).bip (s.tgt.tensor t.src)
  tgt := s.tgt.tensor t.tgt
  f := bip.desc (s.f ▷ₐ t.tgt.obj) (s.tgt.obj ◁ₐ t.f)
  pos := tensor_pos s t

theorem via_join_quot {a : R.C → ℝ} (r : IsReading a) :
    a (s.f.range.quot ⊗ₒ t.f.range.quot) =
      (1 - (s.join t).via a) * a (s.tgt.obj ⊗ₒ t.tgt.obj) := by
  have h := exact_desc_tensor R.rightExact_left R.rightExact_right s.f.exact_range
    s.f.range.proj_epic t.f.exact_range t.f.range.proj_epic
  exact (s.join t).coker_eq r h.1 h.2

theorem resp_join (x : Point R) :
    (s.join t).resp x = s.resp x + t.resp x - s.resp x * t.resp x := by
  apply sub_right_injective (b := (1 : ℝ))
  apply mul_right_cancel₀ (mul_pos s.pos t.pos).ne'
  have h := s.via_join_quot t x.read
  rw [x.tensor, x.tensor, s.quot, t.quot, x.apply_bundle, x.apply_bundle] at h
  refine h.symm.trans ?_
  ring

theorem low : ∃ s : PointTest R, ∀ x, s.resp x = 0 := by
  obtain ⟨s,g,h⟩ := PointTest.exists_short (tUnit R.C)
  -- change arrow to zero
  let t := { s with f := 0 }
  refine ⟨t, fun x => ?_⟩
  rw [t.resp_eq, ← x.rk_map_rep]
  change (len _).rk (x.rep.F.map (0 : Mor s.src.obj s.tgt.obj)) / _ = _
  simp

theorem high : ∃ s : PointTest R, ∀ x, s.resp x = 1 := by
  obtain ⟨s,g,h⟩ := PointTest.exists_short (0 : R.C)
  refine ⟨s, fun x => ?_⟩
  have e := s.point_coker x h.exact h.epic
  rw [x.zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right s.pos.ne')).symm

end PointTest
end OAI.NumberTheory.Langlands.FundamentalCurve
