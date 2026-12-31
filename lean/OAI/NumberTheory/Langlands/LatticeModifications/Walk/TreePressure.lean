module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.SlitPressure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A binary tree amplifier

Each leaf uses a long interval of scales, giving large pressure.
Adjacent vertices have low energy of the difference; therefore
pressure on an interval of k scales can leak across an edge by only
O(√k). Propagate lower bounds to the root using the intervals of
the subtrees.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

open Combinatorics.Langlands

structure PressureTree (N m p : ℕ) (c : ℝ) (v : ℕ → Node → ℝ) : Prop where
  huge : 1000 ≤ (m:ℝ)
  cheap : |c| ≤ m
  leaf (l : ℕ) : l < 2^p → ∀ j < m^4,
    1 ≤ pressure N m (l*m^4+j) (l*m^4+j+1) (v (2^p+l))
  edge (i : ℕ) : 2 ≤ i → i < 2 * 2^p → energy N (fun w => v i w - v (i/2) w) ≤ c^2

namespace PressureTree
variable (N m h l : ℕ)

-- Pressure on the interval of a subtree, of height h, index l
private def reading (v : Node → ℝ) : ℝ :=
  pressure N m (l * 2^h * m^4) ((l+1) * 2^h * m^4) v

private lemma split (v : Node → ℝ) :
    reading N m h (2*l) v + reading N m h (2*l+1) v = reading N m (h+1) l v := by
  unfold reading
  rw [pressure_add, pow_succ]
  congr 1 <;> ring

variable {N m} {p : ℕ} {c : ℝ} {v : ℕ → Node → ℝ} (T : PressureTree N m p c v)
include T

private lemma sq_bound (u : Node → ℝ) :
    (reading N m h l u)^2 ≤ energy N u * (4 * (m:ℝ)^5 * 2^h) := by
  apply le_trans (pressure_sq N m u (by gcongr; omega))
  apply mul_le_mul_of_nonneg_left _ (energy_nonneg ..)
  push_cast
  calc
    _ = 2 * (m+2:ℝ) * (2^h * (m:ℝ)^4) := by ring
    _ ≤ (4 * m) * (2^h * (m:ℝ)^4) :=
      mul_le_mul_of_nonneg_right (by linarith [T.huge]) (by positivity)
    _ = _ := by ring

private lemma loss (i : ℕ) (lo : 2 ≤ i) (hi : i < 2 * 2^p) :
    reading N m h l (v i) - reading N m h l (v (i/2)) ≤ (m:ℝ)^4 / 8 * (3/2)^h := by
  apply le_of_sq_le_sq _ (by positivity)
  unfold reading
  rw [← pressure_sub]
  apply le_trans (T.sq_bound h l _)
  have cost := (T.edge i lo hi).trans (sq_le_sq.mpr (T.cheap.trans (le_abs_self _)))
  calc
    _ ≤ (m:ℝ)^2 * (4 * (m:ℝ)^5 * 2^h) := by gcongr
    _ = (m:ℝ)^7 * 4 * 2^h := by ring
    _ ≤ (m:ℝ)^7 * ((m:ℝ)/64) * ((3/2)^2)^h := by gcongr <;> linarith [T.huge]
    _ = _ := by rw [← pow_mul]; ring

private lemma base (hl : l < 2^p) :
    (m:ℝ)^4 ≤ reading N m 0 l (v (2^p+l)) := by
  have a (j : ℕ) (hj : j ≤ m^4) :
      (j:ℝ) ≤ pressure N m (l*m^4) (l*m^4+j) (v (2^p+l)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc, ← pressure_add N m _ (l*m^4+j)]
      exact add_le_add (ih (by omega)) (T.leaf l hl j hj)
  unfold reading
  simpa [add_mul] using a _ le_rfl

private lemma propagate (d : ℕ) (hd : d+h=p) (hl : l < 2^d) :
    (m:ℝ)^4 / 2 * (2^h + (3/2)^h) ≤ reading N m h l (v (2^d+l)) := by
  induction h generalizing d l with
  | zero =>
    have : d=p := hd
    subst d
    exact le_trans (le_of_eq (by ring)) (T.base l hl)
  | succ h ih =>
    have child (j : ℕ) (hj : j = 2*l ∨ j = 2*l+1) :
        (m:ℝ)^4 / 2 * (2^h + (3/2)^h) - (m:ℝ)^4 / 8 * (3/2)^h ≤
          reading N m h j (v (2^d+l)) := by
      have e : 2^(d+1) = 2^d*2 := pow_succ _ _
      have hp : 2^(d+1) ≤ (2:ℕ)^p := Nat.pow_le_pow_right (by decide) (by omega)
      have loss := T.loss h j (2^(d+1)+j) (by omega) (by omega)
      rw [show (2^(d+1)+j)/2=2^d+l by omega] at loss
      linarith only [loss, ih j (d+1) (by omega) (by omega)]
    rw [← split, pow_succ _ h, pow_succ _ h]
    linarith only [child _ (.inl rfl), child _ (.inr rfl)]

lemma root_energy : 8 * (2:ℝ)^p ≤ energy N (v 1) := by
  have hp : 0 < (m:ℝ) := by linarith [T.huge]
  have h : (m:ℝ)^4 / 2 * 2^p ≤ reading N m p 0 (v 1) := by
    apply le_trans _ (T.propagate p 0 0 (by simp) (by simp))
    gcongr; exact le_add_of_nonneg_right (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 4*(m:ℝ)^5*2^p by positivity)
  apply le_trans _ (T.sq_bound p 0 (v 1))
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
  have k : 32 ≤ (m:ℝ)^3 / 4 := by
    linarith [pow_le_pow_left₀ (by norm_num) T.huge 3]
  linarith only [mul_le_mul_of_nonneg_right k (show 0 ≤ (m:ℝ)^5 * ((2:ℝ)^p)^2 by positivity)]

end PressureTree

open Heat

lemma energy_edge {L : Type*} [Lattice L] [BoundedOrder L]
    {S : L ≃o L} {ρ : RankFn L} {F G : State L} {c : ℤ}
    (hp : ∀ x, ρ (S x) = ρ x) (hb : ρ ⊥ = 0) (ht : 0 < ρ ⊤)
    (h : F ≤ G.shift c) (g : G ≤ F.shift c) (N : ℕ) :
    energy N (fun w => activity (ord S) ρ (boundary S ρ) F w -
      activity (ord S) ρ (boundary S ρ) G w) ≤ (c:ℝ)^2 := by
  have mv := ((ord_states_moves hp F).div_const (ρ ⊤)).sub
    ((ord_states_moves hp G).div_const (ρ ⊤))
  unfold activity
  rw [mv.energy_eq]
  refine (sub_le_self _ (sq_nonneg _)).trans (ave_le _ fun w _ => ?_)
  rw [← sub_div, sq_le_sq, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  have h₁ := (ord S).states.run_mono w h
  have h₂ := (ord S).states.run_mono w g
  rw [run_shift] at h₁ h₂
  apply le_trans (State.abs_tr_sub_le_shift ρ h₁ h₂)
  rw [hb, sub_zero]
  gcongr
  exact le_abs_self _

theorem pointerBound : PointerBound := by
  intro L _ _ m p c S ρ F h
  have cp : 0 ≤ (c:ℝ) := by exact_mod_cast h.cost
  have large : 1000 * ((c:ℝ)+1) ≤ (m:ℝ) := by exact_mod_cast h.large
  apply PressureTree.root_energy (m:=m) (c:=(c:ℝ))
    (v:=fun i => activity (ord S) ρ (boundary S ρ) (F i))
  constructor
  · linarith
  · rw [abs_of_nonneg cp]; linarith
  · intro l hl j hj
    obtain ⟨U,a,s⟩ := h.slit l hl j hj
    apply s.pressure_ge h.pres h.bot h.pos
    apply blockEnd_le
    nlinarith [Nat.mul_le_mul_right (m^4) hl]
  · intro i lo hi
    exact energy_edge h.pres h.bot h.pos (h.edge i lo hi).1 (h.edge i lo hi).2 _

end OAI.NumberTheory.Langlands.LatticeModifications.Walk
