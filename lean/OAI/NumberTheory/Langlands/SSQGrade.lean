module

public import OAI.NumberTheory.Langlands.SSQWin
public import OAI.NumberTheory.Langlands.RankMono.TightGrade
import OAI.NumberTheory.Langlands.Sq.SqLength

/-! # Grading across a strict presentation -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Sq

variable {C : Ac} [Abel C] {X Y X' Y' : C}
variable (q : Sq X Y)

lemma pull_push_grade (U : Sb X) : q.pull (q.push U) = grCut q.lo q.hi U :=
  q.pull_push U

lemma pull_push_alt (U : Sb X) : q.pull (q.push U) = (U ⊔ q.lo) ⊓ q.hi :=
  (q.pull_push_grade U).trans (grCut_alt q.lo_le_hi U)

lemma push_inf {U V : Sb X} (h : U ⊓ V ⊔ q.lo = (U ⊔ q.lo) ⊓ (V ⊔ q.lo)) :
    q.push (U ⊓ V) = q.push U ⊓ q.push V := by
  apply q.pull_injective
  rw [pull_inf, pull_push_alt, pull_push_alt, pull_push_alt, h, inf_inf_inf_comm
    (_ ⊔ _) q.hi, inf_idem]

lemma Square.push_push_le {q : Sq X Y} {r : Sq X' Y'} {f g} (h : q.Square r f g) (U) :
    g.push (q.push U) ≤ r.push (f.push U) := by
  rintro y ⟨z, hz, rfl⟩
  obtain ⟨x,hx,hz⟩ := q.mem_push.mp hz
  exact r.in_push ⟨x,hx,rfl⟩ (h hz)

variable [Measured C]

lemma gap_hi_lo (U) :
    len C Y - rk (q.push U) = gap q.hi U - gap q.lo U := by
  have h := rk_grCut_sub q.lo_le_hi U
  rw [← pull_push_grade, rk_pull] at h
  rw [q.len_eq, gap, gap, inf_comm q.hi, inf_comm q.lo]
  linarith

lemma split_lo {U V}
    (h : gap q.lo U + gap q.lo V = gap q.lo (U ⊔ V) + gap q.lo (U ⊓ V)) :
    U ⊓ V ⊔ q.lo = (U ⊔ q.lo) ⊓ (V ⊔ q.lo) := by
  rw [sup_comm _ q.lo, sup_comm U, sup_comm V]
  refine eq_of_le_of_rk_ge (le_inf (sup_le_sup_left inf_le_left _)
    (sup_le_sup_left inf_le_right _)) ?_
  have e := rk_sup_add_rk_inf (q.lo ⊔ U) (q.lo ⊔ V)
  rw [sup_sup_sup_comm, sup_idem] at e
  simp only [gap_eq] at h
  linarith [rk_sup_add_rk_inf U V]

end OAI.NumberTheory.Langlands.Sq

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ

variable {R : Arith} {X Y : R.Bundle} (q : SSQ X Y)
variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
local notation "x" => s.sp a b X
local notation "y" => s.sp a b Y

lemma sp_push {U}
    (hl : x q.gen.lo ⊔ x U = x (q.gen.lo ⊔ U))
    (hh : x q.gen.hi ⊔ x U = x (q.gen.hi ⊔ U)) :
    y (q.gen.push U) = (q.win v a b).push (x U) := by
  apply (q.win v a b).pull_injective
  rw [← q.sp_pull, Sq.pull_push_grade, Sq.pull_push_grade, ← q.sp_lo s, ← q.sp_hi s]
  symm
  apply (s.spMono a b X).grCut_of_sup q.gen.lo_le_hi
  · rw [sup_comm, sup_comm U]
    exact hl
  · rw [sup_comm, sup_comm U]
    exact hh

lemma sp_push_disjoint {U V}
    (h : (U ⊔ q.gen.lo) ⊓ (V ⊔ q.gen.lo) = q.gen.lo)
    (h' : x U ⊔ x V = ⊤) :
    y (q.gen.push U) ⊓ y (q.gen.push V) = ⊥ := by
  have e : x ((U ⊔ q.gen.lo) ⊓ (V ⊔ q.gen.lo)) = x (U ⊔ q.gen.lo) ⊓ x (V ⊔ q.gen.lo) := by
    apply (s.spMono a b X).inf_of_sup
    apply le_antisymm (sup_le ((s.spMono a b X).monotone le_sup_left)
      ((s.spMono a b X).monotone le_sup_right))
    exact le_top.trans (h'.ge.trans (sup_le_sup ((s.spMono a b X).monotone le_sup_left)
      ((s.spMono a b X).monotone le_sup_left)))
  rw [h,q.sp_lo] at e
  apply bot_unique
  rw [← (q.win v a b).pull_le_pull, Sq.pull_inf, ← q.sp_pull, ← q.sp_pull,
    Sq.pull_push_alt, Sq.pull_push_alt, Sq.pull_bot, e]
  exact inf_le_inf (s.sp_mono _ _ _ inf_le_left) (s.sp_mono _ _ _ inf_le_left)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ
