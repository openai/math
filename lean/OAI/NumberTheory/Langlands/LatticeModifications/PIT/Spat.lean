module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Yearly spans

Two columns to a common viewer. Defect of transport is gap
of the two images. Think of the right column as an isomorphism
up to negligible kernel and cokernel; no choice of splitting
necessary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

namespace Lamp

variable {B : Bench} (p : Lamp B) {X Y Z : p.C}

theorem gap_sup_base (U V : Sb X) :
    p.gap (U ⊔ V) V = p.gap U V := by
  rw [gap_def,gap_def, Mor.push_sup]
  have h : V.proj.push V = ⊥ := by
    exact bot_unique (Mor.push_le_iff.mpr (by rw [Mor.pull_bot,Sb.ker_proj]))
  rw [h,sup_bot_eq]

theorem gap_low {U V : Sb X} (h : U ≤ V) : p.gap U V = 0 := by

  rw [gap_def]
  have k : V.proj.push U = ⊥ :=
    bot_unique (Mor.push_le_iff.mpr (by rw [Mor.pull_bot,Sb.ker_proj]; exact h))
  rw [k]
  refine le_antisymm ?_ (p.ν_nonneg _)
  rw [← Mor.range_zero (0 : p.C) _, ν_range]
  exact (p.ν_epic (Sb.proj_epic _)).trans p.ν_zero.le

theorem gap_cap_pair (U V W : Sb X) :
    p.gap U (V ⊓ W) ≤ p.gap U V + p.gap U W := by
  refine (p.gap_triangle U (U ⊓ V) _).trans (add_le_add ?_ ?_)
  · rw [gap_inf]
  refine (p.gap_anti _ (show (U ⊓ V) ⊓ W ≤ V ⊓ W from inf_le_inf inf_le_right le_rfl)).trans ?_
  rw [gap_inf]
  exact p.gap_mono inf_le_left _

theorem gap_join_pair (U V W : Sb X) :
    p.gap (U ⊔ V) W ≤ p.gap U W + p.gap V W := by
  refine (p.gap_triangle _ (V ⊔ W) W).trans (add_le_add ?_ ?_)
  · refine (p.gap_mono (show U ⊔ V ≤ U ⊔ (V ⊔ W) from sup_le_sup le_rfl le_sup_left) _).trans ?_
    rw [gap_sup_base]
    exact p.gap_anti _ le_sup_right
  · rw [gap_sup_base]

theorem gap_inf_sum {J : Type} (s : Finset J) (U : Sb X) (V : J → Sb X) :
    p.gap U (s.inf V) ≤ ∑ j ∈ s, p.gap U (V j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.sum_empty, gap_low p le_top]
  | @insert j s h ih =>
    rw [Finset.inf_insert, Finset.sum_insert h]
    exact (p.gap_cap_pair ..).trans (add_le_add le_rfl ih)

theorem gap_sup_sum {J : Type} (s : Finset J) (U : J → Sb X) (V : Sb X) :
    p.gap (s.sup U) V ≤ ∑ j ∈ s, p.gap (U j) V := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty, gap_low p bot_le]
  | @insert j s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (p.gap_join_pair ..).trans (add_le_add le_rfl ih)

theorem gap_shadow (f : Mor X Y) (U : Sb X) (V : Sb Y) :
    p.gap V (f.push U) ≤ p.ν f.range.quot + p.gap (f.pull V) U := by
  refine (p.gap_triangle V (f.push (f.pull V)) _).trans (add_le_add ?_ (p.gap_push ..))
  rw [Mor.push_pull, gap_inf, ← gap_top]
  exact p.gap_mono le_top _

theorem gap_show (f : Mor X Y) (U V : Sb X) :
    p.gap U V ≤ p.gap (f.push U) (f.push V) + p.ν f.ker.obj := by
  rw [gap_gc,Mor.pull_push]
  refine (p.gap_triangle U _ V).trans (add_le_add le_rfl ?_)
  rw [sup_comm, gap_sup_base, gap_def]
  nth_rw 1 [← Sb.range_incl f.ker]
  rw [← Mor.range_seq]
  rw [ν_range]
  exact p.ν_epic (Sb.proj_epic _)

end Lamp

/-- Span in the active category. -/
structure Spat (B : Bench) (X Y D : B.N) where
  l : B.Arr X D
  r : B.Arr Y D

namespace Spat

variable {B : Bench} {X Y D X' Y' D' : B.N}
variable (s : Spat B X Y D) (p : Lamp B) (U : p.Cut X) (V : p.Cut Y)

abbrev left := p.eye.map s.l
abbrev right := p.eye.map s.r

def debt := p.gap ((s.left p).push U) ((s.right p).push V)

/-- Shadow of source in right chart. -/
def shadow := (s.right p).pull ((s.left p).push U)
def kernel := p.ν (s.right p).ker.obj
def slack := p.ν (s.right p).range.quot

theorem debt_nonneg : 0 ≤ s.debt p U V := p.gap_nonneg ..

theorem get : s.debt p U V ≤ s.slack p + p.gap (s.shadow p U) V :=
  p.gap_shadow ..

theorem owed : p.gap (s.shadow p U) V ≤ s.debt p U V + s.kernel p :=
  (p.gap_show (s.right p) ..).trans (add_le_add (p.gap_mono
    (Mor.push_le_iff.mpr le_rfl) _) le_rfl)

theorem shift (T : p.Cut X) (W : p.Cut Y) :
    s.debt p U V ≤ p.gap U T + s.debt p T W + p.gap W V :=
  (p.gap_triangle ..).trans (add_le_add
    ((p.gap_triangle ..).trans (add_le_add (p.gap_push ..) le_rfl)) (p.gap_push ..))

theorem top : s.debt p U ⊤ ≤ s.slack p := by
  refine (s.get ..).trans ?_
  rw [p.gap_low le_top, add_zero]

theorem bot : s.debt p ⊥ V = 0 :=
  p.gap_low (by rw [Mor.push_bot]; exact bot_le)

theorem cap (W : p.Cut Y) :
    s.debt p U (V ⊓ W) ≤ s.slack p +
      ((s.debt p U V + s.kernel p) + (s.debt p U W + s.kernel p)) :=
  (s.get ..).trans (add_le_add le_rfl ((p.gap_cap_pair ..).trans
    (add_le_add (s.owed ..) (s.owed ..))))

theorem join (T : p.Cut X) :
    s.debt p (U ⊔ T) V ≤ s.debt p U V + s.debt p T V := by
  rw [debt,Mor.push_sup]
  exact p.gap_join_pair ..

variable {p}

structure Square (s : Spat B X Y D) (s' : Spat B X' Y' D') (p : Lamp B)
    (a : Mor (p.eval X) (p.eval X')) (b : Mor (p.eval Y) (p.eval Y')) : Prop where
  outer : ∃ c, a ≫ₐ s'.left p = s.left p ≫ₐ c ∧ b ≫ₐ s'.right p = s.right p ≫ₐ c

variable {s} {s' : Spat B X' Y' D'}
    {a : Mor (p.eval X) (p.eval X')} {b : Mor (p.eval Y) (p.eval Y')}

theorem forward (q : Square s s' p a b) :
    s'.debt p (a.push U) (b.push V) ≤ s.debt p U V := by
  obtain ⟨c,k,l⟩ := q.outer
  simp only [debt,← Mor.seq_push]
  rw [k,l,Mor.seq_push,Mor.seq_push]
  exact p.gap_push ..

theorem shadow_step (W : p.Cut Y') (q : Square s s' p a b) :
    p.gap (s.shadow p U) (b.pull W) ≤ s'.debt p (a.push U) W + s'.kernel p := by
  rw [← p.gap_gc]
  refine le_trans (p.gap_mono ?_ _) (s'.owed ..)
  obtain ⟨c,k,l⟩ := q.outer
  rw [shadow,shadow,← Mor.push_le_iff (f := s'.right p),
    ← Mor.seq_push b, ← Mor.seq_push a,k,l,Mor.seq_push,Mor.seq_push]
  exact c.push_mono (Mor.push_le_iff.mpr le_rfl)

theorem backward (U : p.Cut X') (V : p.Cut Y') (q : Square s s' p a b) :
    s.debt p (a.pull U) (b.pull V) ≤ s.slack p + (s'.debt p U V + s'.kernel p) :=
  (s.get ..).trans (add_le_add le_rfl ((shadow_step _ _ q).trans
    (add_le_add (p.gap_mono ((s'.left p).push_mono (Mor.push_le_iff.mpr le_rfl)) _) le_rfl)))

section many

variable {J : Type} [Fintype J] {A C E : J → B.N}
variable {t : ∀ j, Spat B (A j) (C j) (E j)}
    (T : ∀ j, p.Cut (A j)) (W : ∀ j, p.Cut (C j))

/-- Detect across a fan of squares. -/
theorem detect {a : ∀ j, Mor (p.eval X) (p.eval (A j))}
    {b : ∀ j, Mor (p.eval Y) (p.eval (C j))} (q : ∀ j, Square s (t j) p (a j) (b j)) :
    s.debt p U V ≤ s.slack p +
      ((∑ j, ((p.gap ((a j).push U) (T j) + (t j).debt p (T j) (W j)) +
          (t j).kernel p)) +
        p.gap (Finset.univ.inf fun j => (b j).pull (W j)) V) := by
  refine (s.get ..).trans (add_le_add le_rfl ((p.gap_triangle ..).trans
    (add_le_add ((p.gap_inf_sum ..).trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)))
  exact (shadow_step _ _ (q j)).trans (add_le_add
    ((p.gap_triangle ..).trans (add_le_add (p.gap_push ..) le_rfl)) le_rfl)

/-- Generation across an incoming fan. -/
theorem generate {a : ∀ j, Mor (p.eval (A j)) (p.eval X)}
    {b : ∀ j, Mor (p.eval (C j)) (p.eval Y)} (q : ∀ j, Square (t j) s p (a j) (b j)) :
    s.debt p U V ≤ p.gap U (Finset.univ.sup fun j => (a j).push (T j)) +
      ∑ j, ((t j).debt p (T j) (W j) + p.gap ((b j).push (W j)) V) := by
  simp only [debt, p.gap_gc (s.left p) U]
  refine (p.gap_triangle ..).trans (add_le_add le_rfl ((p.gap_sup_sum ..).trans ?_))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← p.gap_gc]
  exact (p.gap_triangle ..).trans (add_le_add (forward _ _ (q j)) (p.gap_push ..))

end many
end Spat

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
