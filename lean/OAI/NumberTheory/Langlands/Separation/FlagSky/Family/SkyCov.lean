module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkySlots
import OAI.NumberTheory.Langlands.Separation.SplitCov
import OAI.NumberTheory.Langlands.Separation.Absorb
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Covariance and fresh-cut pairing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky.Family

open Score

private theorem cs_num {x y z p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : z^2 = x^2 + y^2 - 2*p)
    (a : z ≤ x+y) (b : x ≤ z+y) (c : y ≤ z+x) :
    p^2 ≤ x^2 * y^2 := by
  have u : -p ≤ x*y := by nlinarith
  have v : p ≤ x*y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
  rw [← mul_pow]
  exact sq_le_sq' (by linarith) v

theorem cs {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F G : Score L} (hf : F.L2) (hg : G.L2) :
    F.pair G ^ 2 ≤ F.pair F * G.pair G := by
  have h0 : (0 : Score L).L2 := Score2.l2 (0 : Score2 L)
  rw [← d2_zero_sq F, ← d2_zero_sq G]
  apply cs_num (z:=F.d2 G) (d2_nonneg ..) (d2_nonneg ..) (d2_nonneg ..)
  · rw [d2_sq hf hg, d2_zero_sq, d2_zero_sq]
  · rw [d2_comm G]; exact d2_triangle hf h0 hg
  · exact d2_triangle hf hg h0
  · rw [d2_comm F G]; exact d2_triangle hg hf h0

variable {A : ℕ → Stage} {X : Obj A} (P : Family X) {k : ℕ}

def var (n : ℕ) : ℝ := (P.flag n).pair (P.flag n)

def external (Z : Flag X k) (n : ℕ) : ℝ :=
  (P.right k n).pair (up (Fin.castAddEmb n) Z)

def cross (k n : ℕ) := P.external (P.flag k) n

variable {Z : Flag X k}

private theorem external_bound (hz : Z.L2) :
    ∃ C : ℝ, ∀ n, P.external Z n ^ 2 ≤ C * n := by
  obtain ⟨H,h⟩ := P.growth
  refine ⟨H * Z.pair Z, fun n => (cs (P.lp_right ..) (l2_up _ hz)).trans ?_⟩
  rw [right, pair_up, pair_up]
  exact (mul_le_mul_of_nonneg_right (h n) (pair_self_nonneg _)).trans (by apply le_of_eq; ring)

private theorem external_at (hz : Z.L2) {n m : ℕ} (e : Fin n ↪ Fin m) :
    P.external Z n =
      (up (Fin.natAddEmb k) (up e (P.flag n))).pair (up (Fin.castAddEmb m) Z) := by
  rw [external, right, ← pair_up _ _ (addEmb (.refl _) e),
    up_trans _ _ hz, up_trans _ _ (P.lp _), up_trans _ _ (P.lp _),
    castAdd_addEmb, natAdd_addEmb]
  rfl

theorem external_nonpos (hz : Z.L2) (n : ℕ) : P.external Z n ≤ 0 := by
  obtain ⟨C,h⟩ := P.external_bound hz
  refine nonpos_superadd _ _ (fun i j => ?_) h n
  rw [P.external_at hz (Fin.castAddEmb j), P.external_at hz (Fin.natAddEmb i),
    external, right, ← P.add i j, up_add]
  exact pair_add_le (l2_up _ (l2_up _ (P.lp _))) (l2_up _ (l2_up _ (P.lp _))) (l2_up _ hz)

private theorem var_add (i j : ℕ) :
    P.var (i+j) = P.var i + P.var j + 2 * P.cross i j := by
  rw [var, ← P.plus, add_pair_self (P.lp_left ..) (P.lp_right ..), left, right, pair_up, pair_up]
  rw [cross, external, pair_comm (P.right _ _)]; rfl

private theorem total_pair (i j : ℕ) {t : ℕ} (ht : i+j=t) (e : Fin i ↪ Fin t) :
    (up e (P.flag i)).pair (P.flag t) = P.var i + P.cross i j := by
  subst t
  rw [P.sub_pair_same e (Fin.castAddEmb j), ← P.plus]
  have l := (P.left i j).realizes_fst (P.right i j)
  have r := (P.left i j).realizes_snd (P.right i j)
  change (P.left i j).pair _ = _
  rw [l.pair_add l r (P.lp_left ..) (P.lp_left ..) (P.lp_right ..),
    pair_comm _ (P.right _ _), left, pair_up]
  rfl

private theorem total_ineq (i j k : ℕ) :
    (P.var i + P.cross i (j+k)) + (P.var j + P.cross j (i+k)) ≤
      P.var (i+j) + P.cross (i+j) k := by
  let e : Fin (i+j) ↪ Fin (i+j+k) := Fin.castAddEmb k
  rw [← P.total_pair (i+j) k rfl e,
    ← P.total_pair i (j+k) (by omega) ((Fin.castAddEmb j).trans e),
    ← P.total_pair j (i+k) (by omega) ((Fin.natAddEmb i).trans e),
    ← up_trans _ _ (P.lp i), ← up_trans _ _ (P.lp j),
    ← P.add i j, up_add]
  exact pair_add_le (l2_up _ (l2_up _ (P.lp _))) (l2_up _ (l2_up _ (P.lp _))) (P.lp _)

theorem covariance (i n : ℕ) : P.cross i n = 0 := by
  have sub := subadd_cross P.var P.cross P.var_add P.total_ineq i
  refine le_antisymm (P.external_nonpos (P.lp _) n) ?_
  rw [← neg_nonpos]
  obtain ⟨C,h⟩ := P.external_bound (P.lp i)
  refine nonpos_superadd (fun n => -P.cross i n) C (fun j k => ?_) (fun n => ?_) n
  · linarith [sub j k]
  · rw [neg_sq]; exact h n

theorem variance (n : ℕ) : P.var n = n * P.var 1 := by
  induction n with
  | zero =>
    have h := P.var_add 0 0
    rw [P.covariance, add_zero] at h
    push_cast
    linarith
  | succ n ih => rw [P.var_add, P.covariance, ih, Nat.cast_succ]; ring

theorem mean_zero (n : ℕ) : (P.flag n).mean = 0 := by
  have h (c : ℝ) := P.external_nonpos (Z:=constant (L:=(X.slot 0).Lat) c)
    (Score2.constant _).l2 n
  simp [external, up, right] at h
  linarith [h 1, h (-1)]

theorem fresh_cut (k n : ℕ) (t : ℝ) :
    P.external (ind ((P.flag k).ge t)) n = 0 := by
  have hm : (P.right k n).mean = 0 := by simpa [right, mean] using P.mean_zero n
  have he (s : ℝ) : up (Fin.castAddEmb n) (ind ((P.flag k).ge s)) =
      ind ((P.left k n).ge s) := by simp [left, up]
  rw [external, he]
  refine cut_zero (P.lp_right ..) (P.lp_left ..) hm (P.covariance ..) ?_ t
  intro s
  rw [← he]
  exact P.external_nonpos (Score2.ind _).l2 n

end OAI.NumberTheory.Langlands.Separation.FlagSky.Family
