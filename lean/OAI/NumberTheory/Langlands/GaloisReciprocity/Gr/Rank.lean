module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Layer.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Sp
import OAI.NumberTheory.Langlands.RankedGrade
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-!
# Rank and specialization on layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

namespace Slice

open Combinatorics.Langlands

variable {C : Ac} [Abel C] {X Z : C} (s : Slice X Z)

theorem print_inf (u v : Sb Z) :
    s.printCut (u ⊓ v) = s.printCut u ⊓ s.printCut v := by
  rw [printCut, Mor.pull_inf, s.monic.push_inf]; rfl

variable [Ranked (Sb X)] [Ranked (Sb Z)]

def Exact : Prop := ∀ u, rk (s.printCut u) = rk u + rk s.lo

variable {s}

theorem Exact.rk_cut (h : s.Exact) (x : Sb X) :
    rk (s.cut x) = rk (x ⊓ s.hi) - rk (x ⊓ s.lo) := by
  calc
    _ = rk (s.printCut (s.cut x)) - rk s.lo := by rw [h, add_sub_cancel_right]
    _ = _ := by rw [s.print_cut]; exact rk_grCut_sub s.le x

theorem Exact.gap_print (h : s.Exact) (u v : Sb Z) :
    gap (s.printCut u) (s.printCut v) = gap u v := by
  rw [gap, ← print_inf, h, h, add_sub_add_right_eq_sub]; rfl

theorem Exact.gap_cut (h : s.Exact) (x y : Sb X) :
    gap (s.cut x) (s.cut y) ≤ gap x y := by
  rw [← h.gap_print, s.print_cut, s.print_cut]
  simpa using (gap_sup₂ (x ⊓ s.hi) s.lo (y ⊓ s.hi) s.lo).trans
    (add_le_add_left (gap_inf₂ x s.hi y s.hi) _)

end Slice

open ArithmeticIntersections

variable {R : Arith} {v : R.Place} (s : Arith.Specialization v) [s.Good] (a b : ℝ)

theorem sp_push (A B : R.Bundle) {f : Mor A.obj B.obj} (h : f.SatMono) (x : A.Cut) :
    s.sp a b B ((A.map B f).push x) = ((v.reduce a b).map f).push (s.sp a b A x) := by
  symm
  refine eq_of_le_of_rk_ge (s.push_sp_le a b A B f le_rfl) ?_
  rw [s.rk_sp, Arith.rk_sb, R.deg_push_of_monic (h.reduce_monic v a b),
    ← Arith.rk_sb, s.rk_sp]
  have : rk ((A.map B f).push x) = rk x :=
    (len R.G).sb_push_monic ((A.monic_map_iff B f).mpr h.monic) x
  rw [this]

theorem sp_pull (A B : R.Bundle) {f : Mor A.obj B.obj} (h : f.Epic) (x : B.Cut) :
    s.sp a b A ((A.map B f).pull x) = ((v.reduce a b).map f).pull (s.sp a b B x) := by
  have hp := Mixed.Sp.push_of_le s a b A B h ((A.map B f).ker_le_pull x)
  rw [(A.epic_map B h).push_pull] at hp
  rw [← hp, Mor.pull_push, ← Mixed.Sp.ker s a b A B h,
    sup_eq_left.mpr (s.sp_mono a b A ((A.map B f).ker_le_pull x))]

namespace Layer

variable {A : R.Bundle} (g : Layer A)

theorem exact_dry : g.dry.Exact := by
  intro u
  change (len R.G).sb (g.dry.i.push (g.dry.p.pull u)) =
    (len R.G).sb u + (len R.G).sb (g.dry.i.push g.dry.p.ker)
  rw [(len R.G).sb_push_monic g.dry.monic, (len R.G).sb_push_monic g.dry.monic,
    (len R.G).sb_pull, g.dry.epic.range, inf_top_eq]

variable (v) in
theorem exact_wet : (g.wet v a b).Exact := by
  let t := g.wet v a b
  intro u
  change R.deg (t.i.push (t.p.pull u)).obj = R.deg u.obj + R.deg (t.i.push t.p.ker).obj
  rw [R.deg_push_of_monic t.monic, R.deg_push_of_monic t.monic,
    R.deg_pull_of_epic t.epic, add_comm]

theorem sp_print (u) :
    s.sp a b A (g.dry.printCut u) = (g.wet v a b).printCut (s.sp a b g.K u) := by
  change s.sp a b A (g.ig.push (g.pg.pull u)) = _
  rw [sp_push s a b g.J A g.sat, sp_pull s a b g.J g.K g.epic]
  rfl

theorem sp_lo : s.sp a b A g.lo = (g.wet v a b).lo := by
  simpa only [Slice.print_bot, Arith.Specialization.sp_bot] using g.sp_print s a b ⊥

theorem sp_hi : s.sp a b A g.hi = (g.wet v a b).hi := by
  simpa only [Slice.print_top, Arith.Specialization.sp_top] using g.sp_print s a b ⊤

theorem rational_cut {x} (hx : A.Rational x) : g.K.Rational (g.dry.cut x) :=
  (hx.pull g.J g.i).push g.K g.p

omit [s.Good] in
private theorem discrepancy (x y : A.Cut) :
    v.weight * s.excess a b A x y =
      rk (s.sp a b A x ⊓ s.sp a b A y) - v.weight * Arith.width a b * rk (x ⊓ y) := by
  rw [Arith.Specialization.excess, mul_sub, Arith.Place.len,
    mul_div_cancel₀ _ v.weight_pos.ne', ← mul_assoc]
  rfl

private theorem discrepancy' (x y : A.Cut) :
    v.weight * s.excess a b A x y =
      rk (s.sp a b A (x ⊔ y)) - rk (s.sp a b A x ⊔ s.sp a b A y) := by
  rw [s.excess_eq, mul_sub, Arith.Place.len, mul_div_cancel₀ _ v.weight_pos.ne',
    ← mul_assoc, s.rk_sp]
  rfl

private theorem sweep_le (x : A.Cut) :
    gap (s.sp a b g.K (g.dry.cut x)) ((g.wet v a b).cut (s.sp a b A x)) ≤
      v.weight * s.excess a b A (x ⊓ g.hi) g.lo := by

  rw [← (g.exact_wet v a b).gap_print, ← g.sp_print s, Slice.print_cut, Slice.print_cut,
    ← g.sp_hi s, ← g.sp_lo s, discrepancy']
  have m := s.sp_mono a b A
  rw [gap]
  refine sub_le_sub le_rfl (rk_mono (le_inf ?_ ?_))
  · exact sup_le (m le_sup_left) (m le_sup_right)
  · exact sup_le_sup (le_inf (m inf_le_left) (m inf_le_right)) le_rfl

theorem sweep_flat (x : A.Cut) :
    gap (s.sp a b g.K (g.dry.cut x)) ((g.wet v a b).cut (s.sp a b A x)) ≤
      rk (s.sp a b A x ⊓ s.sp a b A g.lo) - v.weight * Arith.width a b * rk (x ⊓ g.lo) := by
  refine (sweep_le s a b g x).trans ?_
  rw [discrepancy, inf_assoc, inf_eq_right.mpr g.dry.le]
  exact sub_le_sub (rk_mono (inf_le_inf (s.sp_mono a b A inf_le_left) le_rfl)) le_rfl

/-- The discrepancy between specializing and taking a layer
is charged to the degree gain for this layer. -/
theorem sweep_cost {x : A.Cut} (hx : A.Rational x) :
    gap (s.sp a b g.K (g.dry.cut x)) ((g.wet v a b).cut (s.sp a b A x)) ≤
      (g.K.d (g.dry.cut x)).toReal -
        ((A.d (x ⊓ g.hi)).toReal - (A.d (x ⊓ g.lo)).toReal) := by

  refine (sweep_le s a b g x).trans ?_
  have hx' : A.Rational (x ⊓ g.hi) := hx.inf g.high.rational
  have hl : A.Rational g.lo := g.low.rational
  have h := Arith.sum_weight_mul_excess_le (v := fun _ : Unit => v)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    (fun _ => s) {()} (fun _ => a) (fun _ => b) hx' hl
  rw [Finset.sum_singleton, inf_assoc, inf_eq_right.mpr g.dry.le,
    ← g.dry.print_cut, g.d_print, EReal.toReal_add] at h
  · linarith only [h]
  · exact A.d_ne_top _
  · exact Arith.Bundle.d_ne_bot.mpr hl
  · exact g.K.d_ne_top _
  · exact Arith.Bundle.d_ne_bot.mpr (g.rational_cut hx)

end Layer

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
