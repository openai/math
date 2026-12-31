module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Heat.Ordinary
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Log

/-!
# Linking slope and ordinary heat

Adjunction sandwich; power activity bounds and effacement states.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk.Heat
open Function

variable {L : Type*} [Lattice L] (H : Heat L) (S : L ≃o L)

/-- Slope-ordinary link: slope plus step respects the shift; on the
image of a slope plus step, the next plus step is ordinary dilation. -/
structure Linked : Prop where
  comm (x) : H.up (S x) = S (H.up x)
  two (x) : H.up (H.up x) = (ord S).up (H.up x)

namespace Linked

open Combinatorics.Langlands

variable {H S} (h : H.Linked S)
include h

/-- Pathwise stable sandwich relations, by a positive step buffer. -/
lemma forward : H.Stable (ord S) (fun x y => H.up x ≤ y) :=
  stable_map H.up_mono h.two

lemma back : (ord S).Stable H (fun x y => H.up x ≤ y) := by
  refine stable_map H.up_mono fun x => ?_
  rw [h.two, ord_up, ord_up, H.gc.l_sup, h.comm]

lemma power (n : ℕ) : H.Stable H (fun x y => S^[n] x ≤ y) := by
  have hcomm : Function.Commute S H.up := fun x => (h.comm x).symm
  exact stable_map (S.monotone.iterate n) (hcomm.iterate_left n)

lemma iterate (n : ℕ) (x : L) :
    H.up^[n] (H.up x) = (ord S).up^[n] (H.up x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply (ord S).up, ih (H.up x), h.two]

lemma block (m b : ℕ) (hb : b < m) (x : L) :
    H.up^[b] (H.up^[m] x) = H.up^[m] x ⊔ S^[b] (H.up^[m] x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine Eq.trans (b := (ord S).up^[b] (H.up^[b.succ + k] x)) ?_ ?_
  · rw [Nat.succ_add, iterate_succ_apply', h.iterate]
  · apply ord_block S
    rw [Nat.succ_add, iterate_succ_apply H.up, h.iterate, iterate_add_apply]
    exact ⟨_, rfl⟩

variable [BoundedOrder L]

lemma states : H.states.Linked (State.liftIso S) where
  comm F := State.ext _ _ fun i => h.comm (F i)
  two F := State.ext _ _ fun i => h.two (F i)

lemma run_shift {F G : State L} {c : ℤ}
    (hfg : H.states.up F ≤ G.shift c) (w : Node) :
    H.states.run w F ≤ ((ord S).states.run w G).shift c :=
  (H.states.le_up _).trans ((h.forward.states c).run (x := F) (y := G) w hfg)

lemma run_shift' {F G : State L} {c : ℤ}
    (hfg : H.states.up G ≤ F.shift c) (w : Node) :
    (ord S).states.run w G ≤ (H.states.run w F).shift c :=
  (H.states.le_up _).trans ((h.back.states c).run (x := G) (y := F) w hfg)

variable {ρ : RankFn L} {v : L → ℝ} {F : State L}

omit h in
lemma slab_mono_index (w : Node) {j k : ℕ} (hjk : j ≤ k) :
    H.states.slab w j F ≤ H.states.slab w k F := by
  unfold slab
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm j, iterate_add_apply]
  exact H.states.le_up_iter _ _

lemma slab_block_shift (w : Node) {m b : ℕ} (hb : b < m) {c : ℤ} (hc : 0 ≤ c)
    (hcost : ∀ i, S^[b] (F i) ≤ F (i+c)) :
    H.states.slab w (m+b) F ≤ (H.states.slab w m F).shift c := by
  have hpow := ((h.power b).states c).slab (x := F) (y := F) w m hcost
  intro i
  have hs := (H.states.slab w m F).le_shift hc i
  specialize hpow i
  simp only [State.shift_apply, states_up_iter_apply, slab] at hs hpow ⊢
  rw [add_comm m, iterate_add_apply, h.block m b hb]
  exact sup_le hs hpow

lemma slab_block_bound (ha : H.Active ρ v) (w : Node) {m b : ℕ} (hb : b < m)
    {c : ℤ} (hc : 0 ≤ c) (hcost : ∀ i, S^[b] (F i) ≤ F (i+c)) :
    b * (H.states.slab w (m+b) F).tr v ≤ c * (ρ ⊤ - ρ ⊥) := by
  have hup := State.tr_mono ρ.monotone (h.slab_block_shift w hb hc hcost)
  simp only [State.tr_shift] at hup
  have he : H.states.up^[b] (H.states.slab w m F) = H.states.slab w (m+b) F := by
    rw [add_comm m, slab, slab, iterate_add_apply]
  have hlow := ha.states.le_up_iter b (H.states.slab w m F)
  rw [he] at hlow
  linarith

omit h in
private lemma dyad {r n : ℕ} (hr : 4 ≤ r) (hle : r ≤ 2^n) :
    ∃ j ≤ n, 2^j < r/2 ∧ r+1 ≤ 8 * 2^j := by
  let j := Nat.log 2 (r/2 - 1)
  have hup : 2^j ≤ r/2 - 1 := Nat.pow_log_le_self _ (by omega)
  have hlo : r/2 - 1 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hlo
  refine ⟨j, ?_, by omega, by omega⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)

lemma activity_bound (ha : H.Active ρ v) {n : ℕ} {c : ℤ} (hc : 0 ≤ c)
    (hinit : F.tr v ≤ c * (ρ ⊤ - ρ ⊥))
    (hcost : ∀ j ≤ n, ∀ i, S^[2^j] (F i) ≤ F (i+c))
    (w : Node) (hw : w.depth ≤ 2^n) :
    (w.depth + 1 : ℝ) * (H.states.run w F).tr v ≤ 8 * (c * (ρ ⊤ - ρ ⊥)) := by
  by_cases hr : 4 ≤ w.depth
  · obtain ⟨j,hj,hb,hb'⟩ := dyad hr hw
    have hbl := h.slab_block_bound ha w hb hc (hcost j hj)
    have he : (H.states.slab w (w.depth/2+2^j) F).tr v = (H.states.run w F).tr v :=
      ha.states.slab_v w (by omega) F
    rw [he] at hbl
    have hr' : (w.depth : ℝ) + 1 ≤ 8 * ((2^j : ℕ) : ℝ) := by exact_mod_cast hb'
    exact (mul_le_mul_of_nonneg_right hr' (ha.states.nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbl (by norm_num))
  · have : w.depth + 1 ≤ 8 := by omega
    exact mul_le_mul (by exact_mod_cast this) ((ha.states.run_le w F).trans hinit)
      (ha.states.nonneg _) (by norm_num)

lemma blocks (w : Node) {j m : ℕ} (hb : 2^j < m)
    {c : ℤ} (hc : 0 ≤ c) (k : ℕ)
    (hcost : ∀ l < j+k, ∀ i, S^[2^l] (F i) ≤ F (i+c)) :
    ∃ t ≥ m, 2^(j+k) < t ∧
      H.states.slab w t F ≤ (H.states.slab w m F).shift (k*c) := by
  induction k with
  | zero => exact ⟨m, le_rfl, hb, by simp⟩
  | succ k ih =>
    obtain ⟨t,ht,hlt,hsh⟩ := ih (fun l hl => hcost l (by omega))
    refine ⟨t+2^(j+k), ht.trans (Nat.le_add_right ..), ?_, ?_⟩
    · rw [← Nat.add_assoc, pow_succ]; omega
    · refine (h.slab_block_shift w hlt hc (hcost _ (by omega))).trans ?_
      simpa [State.shift_shift, add_mul] using State.shift_le_shift hsh c

/-- Effacement state: a controlled shift factors levelwise through a state
of exponentially small scaled activity. Use `k` of order `log n`. -/
lemma efface (ha : H.Active ρ v) {n : ℕ} {c : ℤ} (hc : 0 ≤ c) (k : ℕ)
    (hcost : ∀ j ≤ n+k, ∀ i, S^[2^j] (F i) ≤ F (i+c))
    (w : Node) (hr : 4 ≤ w.depth) (hw : w.depth ≤ 2^n) :
    ∃ G, H.states.slab w (w.depth/2) F ≤ G ∧
      G ≤ (H.states.slab w (w.depth/2) F).shift ((k+1)*c) ∧
      ((w.depth : ℝ) + 1) * 2^k * G.tr v ≤ 8 * (c * (ρ ⊤ - ρ ⊥)) := by
  obtain ⟨j,hj,hb,hb'⟩ := dyad hr hw
  obtain ⟨t,ht,hlt,hsh⟩ := h.blocks w hb hc k (fun l hl => hcost l (by omega))
  refine ⟨H.states.slab w (t+2^(j+k)) F, slab_mono_index w (ht.trans (Nat.le_add_right ..)), ?_, ?_⟩
  · refine (h.slab_block_shift w hlt hc (hcost _ (by omega))).trans ?_
    simpa [State.shift_shift, add_mul] using State.shift_le_shift hsh c
  · have hle : ((w.depth : ℝ) + 1) * 2^k ≤ 8 * ((2^(j+k) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb') (by positivity)
    exact (mul_le_mul_of_nonneg_right hle (ha.states.nonneg _)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.slab_block_bound ha w hlt hc (hcost _ (by omega)))
        (by norm_num))

end Linked
end OAI.NumberTheory.Langlands.LatticeModifications.Walk.Heat
