module

public import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

public import OAI.NumberTheory.Langlands.SemiRotor
import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.RotorRank
import OAI.NumberTheory.Langlands.Spigot.TowerMass
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith

/-!
# Affine rotor theorem

Paper 4 §44. We prove the Hall obstruction directly using the peeling tower:
this will imply dominance too. We allow an additional constant summand
in the test.

* The rank after insertion on a tower is at least root rank times the usual
  mass; the *excess* controls a number of steps of the Hall-image recursion.
  This follows at once from the triangular form.
* A hot multiplier peels recursively. The normalized rank is nonincreasing.
  Thus there is a plateau with tiny excess at any requested height.
* Among the steps of the Hall recursion find one of low growth. It yields
  a Hall witness within budget.
-/

namespace OAI.NumberTheory.Langlands.SemiAct

open scoped Ac
open Spigot Filter

noncomputable section

variable {N C : Ac} [Tensor N] [Abel C]
variable {r : N → ℝ} (ℓ : Length C ℝ) (S : SemiAct C N)
variable {X Z : C} {Y : N} (d : Mor X Z) (f : Mor (S X Y) Z)

namespace ProofTint

/-! ### Hall recursion -/

public abbrev B (v : Spigot Y) := S.map d (aid v.carrier) + S.insert v.val f

def V (v : Spigot Y) : ℕ → Sb (S Z v.carrier)
  | 0 => ⊥
  | i+1 =>
    (S.carried f v.carrier).push ((S.right Y).sub ((B S d f v).pull (V v i)))

abbrev U (v : Spigot Y) (i : ℕ) := (B S d f v).pull (V S d f v i)

theorem hall (v : Spigot Y) (i : ℕ) :
    S.Hall (S.carried f v.carrier) (U S d f v i) (V S d f v (i+1)) := by
  unfold Hall
  rw [V]

abbrev cost (v : Spigot Y) := ℓ.rk (B S d f v)

def extra (v : Spigot Y) (i : ℕ) :=
  ℓ.sb ((B S d f v).range ⊔ V S d f v i) - cost ℓ S d f v

variable (v : Spigot Y)

theorem extra_nonneg (i : ℕ) : 0 ≤ extra ℓ S d f v i :=
  sub_nonneg.mpr (ℓ.sb_mono le_sup_left)

theorem V_mono : Monotone (V S d f v) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le (α := Sb _)
  | succ n ih =>
    exact (S.carried f v.carrier).push_mono
      ((S.right Y).sub_mono ((B S d f v).pull_mono ih))

theorem extra_mono : Monotone (extra ℓ S d f v) :=
  fun _ _ h => sub_le_sub
    (ℓ.sb_mono (sup_le_sup le_rfl (V_mono S d f v h))) le_rfl

theorem size (i : ℕ) :
    ℓ (S X v.carrier) - ℓ.sb (U S d f v i) + ℓ.sb (V S d f v i) =
      cost ℓ S d f v + extra ℓ S d f v i := by
  unfold extra U
  rw [ℓ.sb_pull, inf_comm]
  linarith [ℓ.modular (B S d f v).range (V S d f v i),
    show _ + ℓ.sb (B S d f v).range = _ from ℓ.ker_add_rk (B S d f v)]

/-! ### Rank on a tower -/

variable {S ℓ} (σ : S.RotorSpec r ℓ)
include σ

theorem tower {n} {w : Spigot Y} {p} (t : Tower v n w p) :
    (S.map (aid X) p).push (B S d f w).ker = U S d f v n ∧
      cost ℓ S d f v * mass (r Y) n + extra ℓ S d f v n ≤ cost ℓ S d f w := by
  induction t with
  | leaf => simp [U, V, mass, extra, cost, Length.rk]
  | @fork n botValve w π p q _ sp l rgt ih =>
    -- Read the tower coordinates on any acted-on object.
    let p' (X : C) := S.map (aid X) p
    let q' (X : C) := S.map (aid X) q ≫ₐ (S.assoc ..).inv
    have spl (X : C) : (bip.lift (p' X) (q' X)).IsIso :=
      split_seq (split_map (S.left X) sp) (S.assoc ..).inv_isIso
    -- Lower levels, and the edge feeding from them into the root.
    let a := S.map (B S d f botValve) (aid Y)
    let c := S.map (S.map (aid X) π) (aid Y) ≫ₐ S.carried f v.carrier
    have left : B S d f w ≫ₐ p' Z = p' X ≫ₐ B S d f v + q' X ≫ₐ c := by
      dsimp only [p', q', B, c, carried]
      rw [Mor.add_seq, iwr_slide, Mor.seq_add, add_assoc,
        ← insert_post, l, insert_add, insert_pre, insert_pre, insert_pre,
        Mor.seq_assoc, raₐ% S.assoc_nat, IsoA.inv_hom_seq]

    have right : B S d f w ≫ₐ q' Z = q' X ≫ₐ a := by
      apply (S.assoc Z botValve.carrier Y).hom_isIso.cancel_right.mp
      simp only [q', B, a, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
      rw [Mor.add_seq, iwr_slide, S.add_map, Mor.add_seq, iwr_assoc, Mor.seq_add,
        IsoA.inv_hom_seq, Mor.seq_add,
        ← insert_post, rgt, insert_pre, S.insert_extend _ _ σ.coherent, IsoA.inv_hom_seq]
    obtain ⟨kern, cost_eq⟩ := ℓ.triangular _ _ _ _ (spl X) (spl Z) left right
    have cv : c.push a.ker = V S d f v (n+1) := by
      dsimp only [c]
      rw [Mor.seq_push]
      unfold V
      congr 1
      change ((S.right Y).map _).push ((S.right Y).map _).ker = _
      rw [← (σ.right_exact Y).sub_ker, ← (σ.right_exact Y).sub_push, ih.1]
    rw [cv] at kern cost_eq
    refine ⟨kern, ?_⟩
    change cost ℓ S d f w = _ at cost_eq
    have ha : ℓ.rk a = cost ℓ S d f botValve * r Y := σ.rk_right ..
    have low : cost ℓ S d f v * mass (r Y) n ≤ cost ℓ S d f botValve :=
      (le_add_of_nonneg_right (extra_nonneg ℓ S d f v n)).trans ih.2
    rw [cost_eq, ha, mass]
    unfold extra
    linarith [mul_le_mul_of_nonneg_right low (σ.rank.nonneg Y)]

/-! ### Finding a plateau -/

omit σ in
theorem plateau
    (R T : ℕ → ℝ) (mass : ℕ → ℝ) (E : ℕ → ℝ)
    (h0 : R 0 = 1) (ht : ∀ i, 0 ≤ T i) (hm : ∀ n, 1 ≤ mass n) (he : ∀ i, 0 ≤ E i)
    (rr : ∀ i, R i = R (i+1) * mass (height i))
    (step : ∀ i, T (i+1) * mass (height i) + E i ≤ T i)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, let i := Nat.pair n k
      height i = n+1 ∧ 0 < R (i+1) ∧ T (i+1) + E i ≤ (T 0 + ε) * R (i+1) := by
  let x (i) := T i / R i
  have mp n : 0 < mass n := lt_of_lt_of_le zero_lt_one (hm n)
  have rp i : 0 < R i := by
    induction i with
    | zero => rw [h0]; exact zero_lt_one
    | succ i ih =>
      rw [rr] at ih
      exact pos_of_mul_pos_left ih (mp _).le

  have anti : Antitone x := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp [x]
    calc
      _ = (T (i+1) * mass (height i)) / R i := by
        rw [rr i, mul_div_mul_right _ _ (mp _).ne']
      _ ≤ _ := div_le_div_of_nonneg_right
        ((le_add_of_nonneg_right (he i)).trans (step i)) (rp i).le
  let lo := ⨅ i, x i
  have bd : BddBelow (Set.range x) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact div_nonneg (ht _) (rp _).le⟩
  obtain ⟨j, hj⟩ : ∃ j, x j < lo + ε / mass (n+1) := by
    by_contra! h
    exact (lt_add_of_pos_right lo (div_pos hε (mp (n+1)))).not_ge (le_ciInf h)
  filter_upwards [eventually_ge_atTop j] with k hk
  intro i
  have hi : height i = n+1 := by simp [height, i]
  refine ⟨hi, rp _, ?_⟩
  have upper : T i ≤ lo * R (i+1) * mass (height i) + ε * R (i+1) := by
    have h : x i ≤ lo + ε / mass (height i) := by
      rw [hi]
      exact (anti (hk.trans (Nat.right_le_pair ..))).trans hj.le
    refine ((div_le_iff₀ (rp i)).mp h).trans (le_of_eq ?_)
    rw [rr i, add_mul, ← mul_assoc, mul_comm (R (i+1)), ← mul_assoc (ε / _),
      div_mul_cancel₀ _ (mp _).ne']

  have lower : lo * R (i+1) ≤ T (i+1) := (le_div_iff₀ (rp _)).mp (ciInf_le bd _)
  have tip : lo ≤ T 0 := (ciInf_le bd 0).trans (le_of_eq (by simp [x, h0]))
  linarith only [step i, upper,
    mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr (hm (height i))),
    mul_le_mul_of_nonneg_right tip (rp (i+1)).le]

omit σ in
theorem small_jump (w : ℕ → ℝ) (hw : 0 ≤ w 0)
    {n : ℕ} {b : ℝ} (h : w n < n * b) :
    ∃ j < n, w (j+1) - w j ≤ b := by
  induction n with
  | zero => simp at h; linarith
  | succ n ih =>
    by_cases t : w (n+1) - w n ≤ b
    · exact ⟨n, Nat.lt_succ_self _, t⟩
    · rw [Nat.cast_succ, add_mul, one_mul] at h
      obtain ⟨j, hj, h⟩ := ih (by linarith)
      exact ⟨j, Nat.lt_succ_of_lt hj, h⟩

/-! ### Hall, then dominance -/

variable {v} (hv : v.Rotor r)
include hv

omit σ hv in
public theorem alive {α β : Type*} {L : Filter α} {F : α → Filter β}
    [L.NeBot] [∀ i, (F i).NeBot] : (L.bind F).NeBot := by
  refine ⟨fun h => ?_⟩
  have e : ∀ᶠ _ in L.bind F, False := h.symm ▸ eventually_bot
  obtain ⟨_,t⟩ := (eventually_bind.mp e).exists
  exact t.exists.choose_spec

/-- Hall witnesses along peeling: the same peeled multiplier
can meet finitely many demands. Use two-level filter (height then
time at height), simultaneously landing on plateaus. -/
public theorem frequentHall :
    ∃ L : Filter (Spigot Y), L.NeBot ∧
      ∀ {X Z : C} (d : Mor X Z) (f : Mor (S X Y) Z)
        {ε : ℝ}, 0 < ε → ∀ᶠ w in L,
    ∃ (A : Sb (S X w.carrier)) (G : Sb (S Z w.carrier)),
      0 < r w.carrier ∧ S.Hall (S.carried f w.carrier) A G ∧
      (B S d f w).push A ≤ G ∧
      ℓ (S X w.carrier) - ℓ.sb A + ℓ.sb G ≤ (ℓ.rk (B S d f v) + ε) * r w.carrier := by
  obtain ⟨u, rfl, layers⟩ := hv.hot
  choose p hp using layers
  refine ⟨atTop.bind (fun n => atTop.map (fun k => u (Nat.pair n k + 1))),alive,?_⟩
  intro X Z d f ε he
  refine eventually_bind.mpr ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (ℓ Z / (ε / 2))
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn := hm.trans_le (Nat.cast_le.mpr hn)
  refine eventually_map.mpr ?_
  have good := plateau
    (fun i => r (u i).carrier) (fun i => cost ℓ S d f (u i))
    (mass (r Y)) (fun i => extra ℓ S d f (u (i+1)) (height i))
    hv.rank (fun _ => ℓ.rk_nonneg _) (one_le_mass (σ.rank.nonneg _)) (fun _ => extra_nonneg ..)
    (fun i => (hp i).rank σ.rank) (fun i => (tower d f _ σ (hp i)).2)
    n (half_pos he)
  filter_upwards [good] with k g
  obtain ⟨hi, hpos, hcost⟩ := g
  let i := Nat.pair n k
  let w := u (i+1)
  have hsmall : ℓ.sb (V S d f w n) < n * (ε / 2 * r w.carrier) := by
    refine (ℓ.sb_le _).trans_lt ?_
    rw [σ.len, ← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (half_pos he)).mp hn) hpos
  obtain ⟨j, hj, jump⟩ := small_jump (fun k => ℓ.sb (V S d f w k)) (ℓ.sb_nonneg _) hsmall
  refine ⟨_, _, hpos, hall S d f w j, ?_, ?_⟩
  · rw [U,Mor.push_pull]
    exact inf_le_left.trans (V_mono S d f w (Nat.le_succ _))
  have hj' : j ≤ height i := hi.symm ▸ Nat.le_succ_of_le hj.le
  change _ ≤ (cost ℓ S d f (u 0) + ε) * r w.carrier
  linarith only [hcost, jump, size ℓ S d f w j, extra_mono ℓ S d f w hj']

public theorem affineHall {ε : ℝ} (he : 0 < ε) :
    ∃ (w : Spigot Y) (A : Sb (S X w.carrier)) (G : Sb (S Z w.carrier)),
      0 < r w.carrier ∧ S.Hall (S.carried f w.carrier) A G ∧
      (B S d f w).push A ≤ G ∧
      ℓ (S X w.carrier) - ℓ.sb A + ℓ.sb G ≤ (ℓ.rk (B S d f v) + ε) * r w.carrier := by
  obtain ⟨_,_,h⟩ := frequentHall σ hv
  exact (h d f he).exists

end ProofTint
end
end OAI.NumberTheory.Langlands.SemiAct
