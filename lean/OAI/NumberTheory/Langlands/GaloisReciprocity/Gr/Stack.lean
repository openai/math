module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.BusFare
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Stages

/-!
# Stacking saturated layers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open Combinatorics.Langlands

open scoped Ac

variable {n : ℕ}

section

attribute [local instance] Ranked.completeLattice

/-- The slices+bus operation realizes a grading. -/
theorem Banks.stages {C : Ac} [Abel C] {X Y : C} {Z : Fin n → C}
    [Ranked (Sb X)] [RankCC (Sb X)] [CutOK (Sb X)]
    [Ranked (Sb Y)] [RankCC (Sb Y)] [∀ i, Ranked (Sb (Z i))]
    (c : RankStair n (Sb X)) (s : ∀ i, Slice X (Z i))
    (b : Banks Z Y)
    (hl : ∀ i, (s i).lo = c i.castSucc) (hh : ∀ i, (s i).hi = c i.succ)
    (he : ∀ i, (s i).Exact) (hb : b.Equal)
    (hm : rk (⊤ : Sb Y) = rk (⊤ : Sb X)) :
    Stages c 1 (fun x => b.cash fun i => (s i).cut x) := by
  have left (u : c.Gr) i : (s i).printCut ((s i).cut (u i).val) = (u i).val :=
    (s i).print_surj (by rw [hl]; exact (u i).2) (by rw [hh]; exact (u i).3)
  refine ⟨fun u => b.cash (fun i => (s i).cut (u i).val), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u
    rw [hb, one_mul, rk_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = rk (u i).val - rk (c i.castSucc)
    rw [eq_sub_iff_add_eq, ← congrArg rk (hl i), ← he i, left]
  · intro u v
    rw [hb.gap, one_mul, gap_pi]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (he i).gap_print, left, left, gap_val]
  · rw [mass_grade, one_mul, hm]

  · intro x
    refine congrArg b.cash (funext fun i => ?_)
    rw [RankStair.grade_val, grCut, ← hl, ← hh, ← (s i).print_cut, Slice.cut_print]

end

open ArithmeticIntersections Arith
variable {R : Arith}

/-- A staircase and the corresponding finite grading (stacking saturated layers). -/
structure Stack (A : R.Bundle) (n : ℕ) where
  c : RankStair n A.Cut

namespace Stack

variable {A : R.Bundle} (s : Stack A n)

def L (i : Fin n) : Layer A := Layer.over A (s.c i.castSucc) (s.c i.succ)

@[instance_reducible]
def bus : Bus (fun i => (s.L i).K) := Classical.ofNonempty

abbrev Y := s.bus.Y

def dry (x : A.Cut) : s.Y.Cut := s.bus.dry.cash (fun i => (s.L i).dry.cut x)

def wet (v : R.Place) (a b) (x) :=
  (s.bus.wet v a b).cash (fun i => ((s.L i).wet v a b).cut x)

def Good : Prop := ∀ j, A.Rational (s.c j)

def mist {v : R.Place} (σ : Specialization v) [σ.Good] (a b) :
    RankStair n (Sb (v.reduce a b A.obj)) where
  toFun j := σ.sp a b A (s.c j)
  monotone := (σ.sp_mono a b A).comp s.c.monotone
  first := by rw [s.c.first, σ.sp_bot]
  last := by rw [s.c.last, σ.sp_top]

namespace Good

variable {s}

theorem lo (h : s.Good) i : (s.L i).lo = s.c i.castSucc :=
  (Layer.over_edges (s.c.step i) (h _) (h _)).1

theorem hi (h : s.Good) i : (s.L i).hi = s.c i.succ :=
  (Layer.over_edges (s.c.step i) (h _) (h _)).2

private theorem mass (A : R.Bundle) : rk (⊤ : A.Cut) = A.rank :=
  (len R.G).sb_top _

theorem telescope (F : A.Cut → ℝ) (h : s.Good) :
    ∑ i, (F (s.L i).hi - F (s.L i).lo) = F ⊤ - F ⊥ := by
  simpa only [h.lo, h.hi, RankStair.first, RankStair.last]
    using RankStair.sum_step (fun j => F (s.c j))

theorem rank (h : s.Good) : s.Y.rank = A.rank := by
  have eq i : (s.L i).K.rank = rk (s.L i).hi - rk (s.L i).lo := by
    rw [← mass, eq_sub_iff_add_eq]
    exact ((congrArg rk (s.L i).dry.print_top).symm.trans ((s.L i).exact_dry ⊤)).symm
  rw [s.bus.rank, Finset.sum_congr rfl (fun i _ => eq i), h.telescope, mass]
  have : rk (⊥ : A.Cut) = 0 := (len R.G).sb_bot _
  rw [this, sub_zero]

theorem stages_dry [R.Coherent] (h : s.Good) :
    Stages s.c 1 s.dry :=
  Banks.stages s.c (fun i => (s.L i).dry) s.bus.dry h.lo h.hi
    (fun i => (s.L i).exact_dry) s.bus.equal_dry (by rw [mass, mass, h.rank])

theorem stages_wet [R.Complete] (h : s.Good)
    {v : R.Place} (σ : Specialization v) [σ.Good] (a b) :
    Stages (s.mist σ a b) 1 (s.wet v a b) := by
  refine Banks.stages _ (fun i => (s.L i).wet v a b) (s.bus.wet v a b)
    (fun i => ?_) (fun i => ?_) (fun i => (s.L i).exact_wet v a b) (s.bus.equal_wet v a b) ?_
  · rw [← (s.L i).sp_lo σ, h.lo]; rfl
  · rw [← (s.L i).sp_hi σ, h.hi]; rfl
  · rw [← σ.sp_top a b s.Y, ← σ.sp_top a b A, σ.rk_sp, σ.rk_sp, mass, mass, h.rank]

end Good
end Stack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
