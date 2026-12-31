module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.WindowIso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Tensor and enlargement of window isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith
open scoped Ac

namespace WindowIso

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
variable (x y : ℝ) (A B C : R.Bundle)
variable (u : Mor A.obj B.obj)

local notation "T" X:arg => C.tensor X
local notation "ρ" => AF.map (v.reduce x y)
local notation "u'" => C.obj ◁ₐ u
local notation "W" => v.window x y

theorem cyl (a : A.Cut) :
    s.spTensor x y C A ((tLeft C.gen).sub a) =
      (tLeft C.obj).sub (s.sp x y A a) := by
  rw [Specialization.spTensor, ← Sb.top_tensor, s.sp_top_tensor, ← Mor.seq_push]
  simp

omit [s.Good] in
theorem spSeq :
    ρ (u') ≫ₐ (tAssoc C.obj B.obj W).hom =
      (tAssoc C.obj A.obj W).hom ≫ₐ (C.obj ◁ₐ ρ u) :=
  tAssoc_nat (aid _) u (aid _)

omit [s.Good] in
theorem push_spTensor (X : (T A).Cut) :
    (C.obj ◁ₐ ρ u).push (s.spTensor x y C A X) =
      (tAssoc C.obj B.obj W).hom.push ((ρ (u')).push (s.sp x y (T A) X)) := by
  rw [Specialization.spTensor, ← Mor.seq_push, ← spSeq, Mor.seq_push]

omit [s.Good] in
theorem spAssoc (X : (T A).Cut) :
    (tAssoc C.obj A.obj W).hom.QuotIso (s.sp x y (T A) X) (s.spTensor x y C A X) :=
  ⟨(tAssoc ..).hom_monic.pull_push _, by rw [(tAssoc ..).hom_epic.range, top_sup_eq]⟩

omit [s.Good] in
theorem spTensor_iff (X : (T A).Cut) (Y : (T B).Cut) :
    (ρ (u')).QuotIso (s.sp x y (T A) X) (s.sp x y (T B) Y) ↔
    (C.obj ◁ₐ ρ u).QuotIso (s.spTensor x y C A X) (s.spTensor x y C B Y) := by
  have a := spAssoc s x y A C X
  have b := spAssoc s x y B C Y
  constructor
  · intro h
    have k := h.seq b
    rw [spSeq] at k
    constructor
    · exact (tAssoc ..).hom_epic.pull_injective (by rw [← Mor.seq_pull, k.pull, a.pull])
    · simpa only [Mor.range_seq, (tAssoc ..).hom_epic.range, Mor.push_top] using k.range
  · intro h
    exact Mor.QuotIso.of_seq (by rw [spSeq]; exact a.seq h) b

variable {A B s u}

theorem tensor {a : A.Cut} {b : B.Cut} (h : WindowIso s A B u a b) :
    WindowIso s (T A) (T B) (u') ((tLeft C.gen).sub a) ((tLeft C.gen).sub b) := by
  intro x y
  rw [spTensor_iff, cyl, cyl]
  exact (h x y).map (tLeft_rightExact _)

theorem larger {a X : A.Cut} {b Y : B.Cut} (h : WindowIso s A B u a b)
    (g : (A.map B u).QuotIso X Y) (hy : b ≤ Y) :
    WindowIso s A B u X Y :=
  of_range g fun x y => top_unique
    ((h x y).range.ge.trans (sup_le_sup le_rfl (s.sp_mono _ _ _ hy)))

variable {C}

theorem tensor_larger {a : A.Cut} {b : B.Cut} {X : (T A).Cut} {Y : (T B).Cut}
    (h : WindowIso s A B u a b)
    (g : (A.map B u).QuotIso a b) (hy : (tLeft C.gen).sub b ≤ Y)
    (e : (C.gen ◁ₐ A.map B u).pull Y = X) :
    WindowIso s (T A) (T B) (u') X Y := by
  refine (h.tensor C).larger ?_ hy
  rw [Bundle.map_tensor,Bundle.map_aid]
  exact (g.map (tLeft_rightExact _)).larger hy e

end WindowIso
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
