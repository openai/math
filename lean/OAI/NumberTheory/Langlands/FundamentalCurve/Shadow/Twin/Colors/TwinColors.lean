module

public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.SupIndep
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Projective colors in a wire system
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
open scoped Ac
open Finset

variable {C : Ac} {X Y : C}

structure Colors (I : Type*) [Fintype I] (X : C) where
  proj : I → Mor X X
  orth [DecidableEq I] (i j) : proj i * proj j = if i = j then proj i else 0
  full : ∑ i, proj i = 1

namespace Colors

variable {I J : Type*} [Fintype I] [Fintype J]
variable (p : Colors I X)

theorem idem (i) : p.proj i * p.proj i = p.proj i := by
  classical
  rw [orth,ite_eq_left rfl]

def sum (s : Finset I) : Mor X X := ∑ i ∈ s, p.proj i

theorem sum_proj (s : Finset I) (i : I) [Decidable (i ∈ s)] :
    p.sum s * p.proj i = if i ∈ s then p.proj i else 0 := by
  classical
  by_cases h : i ∈ s <;> simp [sum,sum_mul,orth,h]


open Classical in
noncomputable def total (s : Set I) := p.sum (univ.filter (· ∈ s))

theorem total_proj (s : Set I) (i : I) [Decidable (i ∈ s)] :
    p.total s * p.proj i = if i ∈ s then p.proj i else 0 := by
  classical
  rw [total,sum_proj]
  by_cases h : i ∈ s <;> simp [h]

theorem marginal (q : Colors J Y) (g : Mor Y Y →+* Mor X X)
    (f : I → J) (absorb : ∀ i, g (q.proj (f i)) * p.proj i = p.proj i) (s : Set J) :
    p.total (f ⁻¹' s) = g (q.total s) := by
  classical
  have h (i : I) : p.total (f ⁻¹' s) * p.proj i = g (q.total s) * p.proj i := by
    rw [total_proj, ← absorb i, ← mul_assoc (g (q.total s)), ← map_mul,total_proj]
    by_cases e : f i ∈ s <;> simp [e]
  rw [← mul_one (p.total _), ← mul_one (g (q.total s)), ← p.full, mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => h i

variable [Tensor C] (S : WireSys C)

theorem range_sum (s : Finset I) :
    s.sup (fun i => S.map (p.proj i) ⊤) = S.map (p.sum s) ⊤ := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have e := p.sum_proj s i
    rw [ite_eq_left hi,Mor.mul_def] at e
    rw [← e, S.map_seq]
    exact S.map_mono _ le_top

  · unfold sum
    induction s using Finset.induction with
    | empty => simp
    | @insert _ _ e ih =>
      rw [sum_insert e,sup_insert]
      exact (S.map_add_le ..).trans (sup_le_sup le_rfl ih)

theorem spans :
    univ.sup (fun i => S.map (p.proj i) ⊤) = ⊤ := by
  rw [range_sum,sum,p.full,Mor.one_def,S.map_aid]

private theorem disjoint_proj (i : I) : Disjoint (S.map (p.proj i) ⊤) (S.pre (p.proj i) ⊥) := by
  intro r hr kr
  have h : S.map (1 - p.proj i) r ≤ ⊥ := by
    refine (S.map_mono _ hr).trans ?_
    rw [← S.map_seq, ← Mor.mul_def, sub_mul,one_mul,p.idem,sub_self,S.map_zero]
  have e := S.map_add_le (1 - p.proj i) (p.proj i) r
  rw [sub_add_cancel,Mor.one_def,S.map_aid] at e
  exact e.trans (sup_le h (S.map_le_iff.mpr kr))


theorem indep : univ.SupIndep fun i => S.map (p.proj i) ⊤ := by
  classical
  intro t _ i _ hit
  apply (p.disjoint_proj S i).mono_right
  apply Finset.sup_le
  intro j hj
  apply S.map_le_iff.mp
  rw [← S.map_seq, ← Mor.mul_def,p.orth,ite_eq_right (show i ≠ j from fun e => hit (e ▸ hj)),
    S.map_zero]

theorem absorbs_range (faith : ∀ {X Y : C} (f : Mor X Y), S.map f ⊤ = ⊥ → f = 0)
    (i : I) (f : Mor Y X) (h : S.map f ⊤ ≤ S.map (p.proj i) ⊤) :
    f ≫ₐ p.proj i = f := by
  have e : f ≫ₐ (p.proj i - 1) = 0 := by
    apply faith
    rw [S.map_seq]
    apply bot_unique
    refine (S.map_mono _ h).trans ?_
    rw [← S.map_seq, ← Mor.mul_def,sub_mul,p.idem,one_mul,sub_self,S.map_zero]
  rwa [Mor.seq_sub,Mor.one_def,Mor.seq_aid,sub_eq_zero] at e

end Colors
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Twin
