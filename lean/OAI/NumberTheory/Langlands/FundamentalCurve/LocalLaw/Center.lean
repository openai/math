module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Window
public import Mathlib.Algebra.Order.Group.End
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Centered automorphisms

Here is a lattice method for P2's simultaneous measurements
(`fc:localu:plate`) in the situation we need: commuting translations.

A centered automorphism `g` is one such that every point is the midpoint
of its translates by `g` and `g⁻¹`. Such automorphisms translate ranks,
preserve gaps, and can be orthogonally split into positive and negative
parts, themselves centered automorphisms. They also compose as long as
they commute. We'll exploit this later to find a lattice-ordered abelian
group of translations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

variable {L : Type*} [Lattice L] [Ranked L] [Window L]

/-- Centered automorphism (throughout the lattice). Formulated as the
order bounds giving the midpoint identity. -/
structure Center (g : L ≃o L) : Prop where
  maps_roll (x s) : g (roll s x) = roll s (g x)
  low (x s) : roll s (g x) ⊓ roll (-s) (g⁻¹ x) ≤ x
  high (x s) : x ≤ roll s (g x) ⊔ roll (-s) (g⁻¹ x)

namespace Center

variable {g h : L ≃o L}

theorem inv (hg : Center g) : Center g⁻¹ where
  maps_roll x s := by
    rw [← g.injective.eq_iff, hg.maps_roll, RelIso.apply_inv_self, RelIso.apply_inv_self]
  low x s := by
    rw [inv_inv, inf_comm]
    simpa only [neg_neg] using hg.low x (-s)
  high x s := by
    rw [inv_inv, sup_comm]
    simpa only [neg_neg] using hg.high x (-s)

private def half : Fraction := ⟨1/2, by constructor <;> norm_num⟩

private theorem mid_eq (hg : Center g) (x s) :
    blend half (roll s (g x)) (roll (-s) (g⁻¹ x)) = x := by
  have e t : (half.val - 1) * t + -s = -(half.val*t+s) := by
    change (1/2 - 1) * t + -s = -(1/2*t+s)
    ring
  apply le_antisymm
  · rw [blend_le]
    intro t
    rw [roll_roll, roll_roll, e]
    exact hg.low ..
  · rw [le_blend]
    intro t
    rw [roll_roll, roll_roll, e]
    exact hg.high ..

private theorem mid (hg : Center g) (x) : blend half (g x) (g⁻¹ x) = x := by
  simpa only [neg_zero, roll_zero] using mid_eq hg x 0

theorem mul (hg : Center g) (hh : Center h) (comm : Commute g h) :
    Center (g*h) where
  maps_roll x s := by rw [RelIso.mul_apply, RelIso.mul_apply, hh.maps_roll, hg.maps_roll]
  low x s := by
    let z := roll s ((g*h) x) ⊓ roll (-s) ((g*h)⁻¹ x)
    have hl : g⁻¹ z ≤ roll s (h x) := by
      rw [← g.le_iff_le, RelIso.apply_inv_self, hg.maps_roll]
      exact inf_le_left
    have hr : g z ≤ roll (-s) (h⁻¹ x) := by
      rw [← (g⁻¹).le_iff_le, RelIso.inv_apply_self, hg.inv.maps_roll,
        ← RelIso.mul_apply g⁻¹,
        ← mul_inv_rev, ← comm.eq]
      exact inf_le_right
    have hz := hg.inv.mid z
    rw [inv_inv] at hz
    exact hz.symm.trans_le ((blend_mono half hl hr).trans_eq (hh.mid_eq x s))
  high x s := by
    let z := roll s ((g*h) x) ⊔ roll (-s) ((g*h)⁻¹ x)
    have hl : roll s (h x) ≤ g⁻¹ z := by
      rw [← g.le_iff_le, RelIso.apply_inv_self, hg.maps_roll]
      exact le_sup_left
    have hr : roll (-s) (h⁻¹ x) ≤ g z := by
      rw [← (g⁻¹).le_iff_le, RelIso.inv_apply_self, hg.inv.maps_roll,
        ← RelIso.mul_apply g⁻¹,
        ← mul_inv_rev, ← comm.eq]
      exact le_sup_right
    have hz := hg.inv.mid z
    rw [inv_inv] at hz
    exact (hh.mid_eq x s).symm.trans_le ((blend_mono half hl hr).trans_eq hz)

private theorem roll_inv (s : ℝ) (x : L) : (roll s)⁻¹ x = roll (-s) x := by
  apply (roll s).injective
  simp

theorem center_roll (t : ℝ) : Center (roll t : L ≃o L) where
  maps_roll _ _ := by rw [roll_roll, roll_roll, add_comm]
  low x s := by
    rw [roll_inv, roll_roll, roll_roll, ← neg_add]
    rcases le_total (s+t) 0 with h | h
    · exact inf_le_left.trans (roll_le h x)
    · exact inf_le_right.trans (roll_le (neg_nonpos.mpr h) x)
  high x s := by
    rw [roll_inv, roll_roll, roll_roll, ← neg_add]
    rcases le_total (s+t) 0 with h | h
    · exact (le_roll (neg_nonneg.mpr h) x).trans le_sup_right
    · exact (le_roll h x).trans le_sup_left

theorem one : Center (1 : L ≃o L) := by
  have h : (1 : L ≃o L) = roll 0 := by ext x; exact (roll_zero _).symm
  exact h.symm ▸ center_roll 0

theorem split_low (hg : Center g) (x s) :
    (x ⊓ roll s (g x)) ⊔ (x ⊓ roll (-s) (g⁻¹ x)) = x := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  apply (hg.mid x).symm.trans_le
  rw [blend_le]
  intro t
  let a := half.val * t
  rw [show (half.val - 1) * t = -a by dsimp [a,half]; ring]
  rcases le_total a s with h|h
  · exact (le_inf (hg.low x a) (inf_le_left.trans (roll_mono h _))).trans le_sup_left
  · exact (le_inf (hg.low x a)
      (inf_le_right.trans (roll_mono (neg_le_neg h) _))).trans le_sup_right

theorem split_high (hg : Center g) (x s) :
    (x ⊔ roll s (g x)) ⊓ (x ⊔ roll (-s) (g⁻¹ x)) = x := by
  apply le_antisymm _ (le_inf le_sup_left le_sup_left)
  apply le_trans _ (hg.mid x).le
  rw [le_blend]
  intro t
  let a := half.val * t
  rw [show (half.val - 1) * t = -a by dsimp [a,half]; ring]
  rcases le_total s a with h|h
  · exact inf_le_left.trans (sup_le (hg.high x a) ((roll_mono h _).trans le_sup_left))
  · exact inf_le_right.trans (sup_le (hg.high x a)
      ((roll_mono (neg_le_neg h) _).trans le_sup_right))

/-- Positive part, acting by the join with `g`. -/
def pos (hg : Center g) : L ≃o L :=
  let f := fun x => x ⊔ g x
  let i := fun y => y ⊓ g⁻¹ y
  have li (x) : i (f x) = x := by
    unfold i f
    rw [map_sup, RelIso.inv_apply_self, sup_comm (g⁻¹ x)]
    simpa only [roll_zero,neg_zero] using hg.split_high x 0
  have ri (x) : f (i x) = x := by
    unfold i f
    rw [map_inf, RelIso.apply_inv_self, inf_comm (g x), sup_comm]
    simpa only [roll_zero,neg_zero] using hg.split_low x 0
  { toFun := f
    invFun := i
    left_inv := li
    right_inv := ri
    map_rel_iff' := by
      intro x y
      constructor
      · intro h
        rw [← li x, ← li y]
        exact inf_le_inf h ((g⁻¹).monotone h)
      · exact fun h => sup_le_sup h (g.monotone h) }

theorem pos_apply (hg : Center g) (x) : hg.pos x = x ⊔ g x := rfl
theorem pos_inv_apply (hg : Center g) (x) : hg.pos⁻¹ x = x ⊓ g⁻¹ x := rfl

theorem center_pos (hg : Center g) : Center hg.pos where
  maps_roll _ _ := by rw [pos_apply, pos_apply, hg.maps_roll, map_sup]
  low x s := by
    rw [pos_apply, pos_inv_apply, map_sup, map_inf]
    rcases le_total 0 s with h|h
    · exact inf_le_right.trans (inf_le_left.trans (roll_le (neg_nonpos.mpr h) x))
    · refine le_trans ?_ (hg.split_high x s).le
      exact inf_le_inf (sup_le_sup (roll_le h x) le_rfl) (inf_le_right.trans le_sup_right)
  high x s := by
    rw [pos_apply, pos_inv_apply, map_sup, map_inf]
    rcases le_total 0 s with h|h
    · exact (le_roll h x).trans (le_sup_left.trans le_sup_left)
    · refine (hg.split_low x s).symm.trans_le ?_
      exact sup_le_sup (inf_le_right.trans le_sup_right)
        (inf_le_inf (le_roll (neg_nonneg.mpr h) x) le_rfl)

theorem commute_pos (hg : Center g) (hc : Commute h g) : Commute h hg.pos := by
  unfold Commute SemiconjBy
  ext x
  rw [RelIso.mul_apply, RelIso.mul_apply, pos_apply, pos_apply, map_sup,
    ← RelIso.mul_apply h g, hc.eq]
  rfl

private theorem rk_next (hg : Center g) (x) :
    rk (g x) - rk x = rk x - rk (g⁻¹ x) := by
  have hr := rk_blend half (g x) (g⁻¹ x)
  rw [hg.mid] at hr
  dsimp [half] at hr
  linarith

private theorem rk_pow (hg : Center g) (x) (n : ℕ) :
    rk ((g^n) x) - rk x = n * (rk (g x) - rk x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ,RelIso.mul_apply, Nat.cast_add,Nat.cast_one]
      have h := ih (g x)
      rw [hg.rk_next (g x), RelIso.inv_apply_self] at h
      linarith

/-- Rank displacement is independent of point. -/
theorem rk_translation (hg : Center g) (x y) :
    rk (g x) - rk x = rk (g y) - rk y := by
  suffices ∀ x y, rk (g x) - rk x ≤ rk (g y) - rk y from
    le_antisymm (this x y) (this y x)
  intro x y
  obtain ⟨s,hs⟩ := reach x y
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt ((rk y + s - rk x) / ((rk (g x)-rk x)-(rk (g y)-rk y)))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hn
  have hr := rk_mono ((g^n).monotone hs)
  have hh := hg.rk_pow (roll s y) n
  rw [rk_roll,hg.maps_roll,rk_roll,add_sub_add_right_eq_sub] at hh
  linarith [hg.rk_pow x n]

theorem le_of_le (hg : Center g) (x y) (h : g x ≤ x) : g y ≤ y := by
  have hv := hg.center_pos.rk_translation y x
  rw [pos_apply,pos_apply,sup_eq_left.mpr h] at hv
  rw [← sup_eq_left]
  exact (eq_of_le_of_rk_ge le_sup_left (by linarith)).symm

end Center

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
