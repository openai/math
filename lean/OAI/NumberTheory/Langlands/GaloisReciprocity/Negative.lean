module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam
public import OAI.NumberTheory.Langlands.Weight.RankedWeight
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Tactic.LinearCombination

/-!
# Primal negative to screen

Turning primal, not-yet-normalized observations into emitter screens.
Also converting a monotone specialization scaling rank into a beam.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open OrderDual

/-- A primal negative. -/
structure Negative (S : Static) where
  size : ℝ
  Cut : Alphabet → Type
  [lattice (A) : CompleteLattice (Cut A)]
  [ranked (A) : Ranked (Cut A)]
  [ok (A) : CutOK (Cut A)]
  rk_top (A) : rk (⊤ : Cut A) = size
  push {A B} : Port A B → Cut A → Cut B
  push_refl {A} (x : Cut A) : push (.refl A) x = x
  push_trans {A B C} (f : Port A B) (g : Port B C) (x : Cut A) :
    push (f.trans g) x = push g (push f x)
  rk_push {A B} (f : Port A B) (x : Cut A) : rk (push f x) = rk x
  push_top {A B} (f : Port A B) : push f ⊤ = ⊤
  push_bot {A B} (f : Port A B) : push f ⊥ = ⊥
  push_inf {A B} (f : Port A B) (x y : Cut A) :
    push f (x ⊓ y) = push f x ⊓ push f y
  push_sup {A B} (f : Port A B) (x y : Cut A) :
    push f (x ⊔ y) = push f x ⊔ push f y
  st {A} : S.Cut A → Cut A
  rk_st {A} (d : S.Cut A) : rk (st d) = size * (1 - rk d)
  st_top {A} : st (⊤ : S.Cut A) = ⊥
  st_bot {A} : st (⊥ : S.Cut A) = ⊤
  st_inf {A} (c d : S.Cut A) : st (c ⊓ d) = st c ⊔ st d
  st_sup {A} (c d : S.Cut A) : st (c ⊔ d) = st c ⊓ st d
  st_push {A B} (f : Port A B) (d : S.Cut A) : st (S.push f d) = push f (st d)
  indep {A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (x : Cut A) (d : S.Cut B) :
    rk (push f x ⊓ push g (st d)) = rk x * (1 - rk d)

namespace Negative

attribute [instance] lattice ranked ok

variable {S : Static} (N : Negative S) {A B C : Alphabet}

theorem indep_sup {f : Port A C} {g : Port B C}
    (h : f.Apart g) (x : N.Cut A) (d : S.Cut B) :
    rk (N.push f x ⊔ N.push g (N.st d)) = rk x * rk d + N.size * (1 - rk d) := by
  have e := rk_sup_add_rk_inf (N.push f x) (N.push g (N.st d))
  rw [N.indep h, rk_push, rk_push, rk_st] at e
  linear_combination e

theorem nonneg : 0 ≤ N.size := (N.rk_top finiteKit.unit) ▸ rk_nonneg _

def scale : PosReal :=
  if h : 0 < N.size then ⟨N.size⁻¹, inv_pos.mpr h⟩ else 1

theorem scale_size : N.scale * N.size = 1 ↔ 0 < N.size := by
  rcases N.nonneg.eq_or_lt with h | h
  · simp [← h]
  · exact iff_of_true (by rw [scale, dite_eq_left h]; exact inv_mul_cancel₀ h.ne') h

abbrev Shade (A : Alphabet) := Weight N.scale (N.Cut A)ᵒᵈ

def read (x : N.Shade A) := x.val.ofDual
def write (x : N.Cut A) : N.Shade A := ⟨toDual x⟩

theorem rk_dual (x : (N.Cut A)ᵒᵈ) : rk x = N.size - rk x.ofDual := by
  simpa [Ranked.dualOffset_eq, CutOK.rk_bot, rk_top] using rk_toDual x.ofDual

theorem rk_eq (x : N.Shade A) : rk x = N.scale * (N.size - rk (N.read x)) :=
  congrArg (_ * ·) (N.rk_dual x.val)

theorem rk_write (x : N.Cut A) : rk (N.write x) = N.scale * (N.size - rk x) :=
  N.rk_eq _

/-- Positive playing on screen. -/
@[instance_reducible] def screen : Screen S where
  rank := N.scale * N.size
  rank_spec := by
    rcases N.nonneg.eq_or_lt with h|h
    · exact .inl (by rw [← h, mul_zero])
    · exact .inr (N.scale_size.mpr h)
  Cut := N.Shade
  rk_top A := by
    change rk (N.write (⊥ : N.Cut A)) = _
    rw [rk_write, CutOK.rk_bot, sub_zero]
  push f x := N.write (N.push f (N.read x))
  push_refl x := congrArg N.write (N.push_refl (N.read x))
  push_trans f g x := congrArg N.write (N.push_trans f g (N.read x))
  rk_push f x := by rw [rk_write, rk_push, ← rk_eq]
  push_top f := congrArg N.write (N.push_bot f)
  push_bot f := congrArg N.write (N.push_top f)
  push_inf f x y := congrArg N.write (N.push_sup f (N.read x) (N.read y))
  push_sup f x y := congrArg N.write (N.push_inf f (N.read x) (N.read y))
  st d := N.write (N.st d)
  rk_st d := by rw [rk_write, rk_st]; ring
  st_top := congrArg N.write N.st_top
  st_bot := congrArg N.write N.st_bot
  st_inf c d := congrArg N.write (N.st_inf c d)
  st_sup c d := congrArg N.write (N.st_sup c d)
  st_push f d := congrArg N.write (N.st_push f d)
  indep {_ _ _ f g} h x d := by
    change rk (N.write (N.push f (N.read x) ⊔ N.push g (N.st d))) = _
    rw [rk_write, N.indep_sup h, rk_eq]
    ring

def raw : N.screen.Cut A ≃o (N.Cut A)ᵒᵈ :=
  Weight.valOrderIso

theorem rk_raw (x : N.screen.Cut A) : rk (N.raw x) = N.size * rk x := by
  change rk _ = _ * (N.scale * rk (N.raw x))
  rcases N.nonneg.eq_or_lt with h|h
  · rw [← h, zero_mul]
    refine le_antisymm ?_ (rk_nonneg _)
    rw [rk_dual, ← h]
    exact sub_nonpos.mpr (rk_nonneg _)
  · rw [← mul_assoc, mul_comm N.size, N.scale_size.mpr h, one_mul]

/-- Beam from a monotone rank-scaling family. -/
def beam (M : Negative S) (r : ℝ) (hr : 0 ≤ r) (hs : M.size = r * N.size)
    (p : ∀ {A}, N.Cut A → M.Cut A) (hm : ∀ {A}, Monotone (@p A))
    (hp : ∀ {A B} (f : Port A B) (x), p (N.push f x) = M.push f (p x))
    (ht : ∀ {A} (d : S.Cut A), p (N.st d) = M.st d)
    (hk : ∀ {A} (x : N.Cut A), rk (p x) = r * rk x) :
    Beam N.screen M.screen where
  cut x := M.write (p (N.read x))
  monotone {_} := fun _ _ h => hm h
  bound A := by
    refine ⟨M.scale * r / N.scale, div_nonneg
      (mul_nonneg M.scale.property.le hr) N.scale.property.le, fun x y _ => ?_⟩
    change rk (M.write _) - rk (M.write _) ≤ _ * (rk (y : N.Shade A) - rk (x : N.Shade A))
    rw [rk_write, rk_write, hk, hk, N.rk_eq y, N.rk_eq x, ← mul_sub (N.scale : ℝ),
      ← mul_assoc, div_mul_cancel₀ _ N.scale.property.ne']
    exact le_of_eq (by ring)
  cut_push f x := congrArg M.write (hp f (N.read x))
  cut_st d := congrArg M.write (ht d)
  cut_box {_ _ _ f g} h x d := congrArg M.write
    (show p (N.push f (N.read x) ⊔ N.push g (N.st d)) =
      M.push f (p (N.read x)) ⊔ M.push g (M.st d) by
      symm
      apply eq_of_le_of_rk_ge
      · rw [← ht, ← hp, ← hp]; exact sup_le (hm le_sup_left) (hm le_sup_right)
      · rw [hk, N.indep_sup h, M.indep_sup h, hk, hs]
        exact le_of_eq (by ring))
  cut_hull {_ _ _ f g} h x d := congrArg M.write
    (show p (N.push f (N.read x) ⊓ N.push g (N.st d)) =
      M.push f (p (N.read x)) ⊓ M.push g (M.st d) by
      apply eq_of_le_of_rk_ge
      · rw [← ht, ← hp, ← hp]; exact le_inf (hm inf_le_left) (hm inf_le_right)
      · rw [hk, N.indep h, M.indep h, hk, mul_assoc])

end Negative
end OAI.NumberTheory.Langlands.GaloisReciprocity
