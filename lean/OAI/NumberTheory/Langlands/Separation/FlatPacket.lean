module

public import OAI.NumberTheory.Langlands.WordLens
import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Flat patches are additive

Only nested distances and the base/singleton orthogonality estimate needed;
no bootstrapping asymptotic orthogonality via grading at larger blocks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation

open Score

section

variable {Λ : Type*} [CompleteLattice Λ] [Ranked Λ] [CutOK Λ]
    {X Y T : Score Λ}

theorem npair_concave (hx : X.L2) (hy : Y.L2) (ht : T.L2) :
    X.npair T + Y.npair T ≤ (X + Y).npair T := by
  unfold npair
  rw [← add_div]
  exact div_le_div_of_nonneg_right (pair_add_le hx hy ht) (rk_nonneg _)

theorem npair_add_self (hx : X.L2) (hy : Y.L2) :
    (X+Y).npair (X+Y) = X.npair X + Y.npair Y + 2 * X.npair Y := by
  unfold npair
  rw [add_pair_self hx hy]
  ring

private theorem add_error (hx : X.L2) (hy : Y.L2) (ht : T.L2) :
    (X+Y).nd2 T ^ 2 ≤ (T.nd2 X)^2 + (Y.nd2 0)^2 -
      2 * (T.npair Y - X.npair Y) := by
  rw [nd2_sq (hx.add hy) ht, nd2_sq ht hx, nd2_zero_sq,
    npair_add_self hx hy, npair_comm T X, npair_comm T Y]
  linarith [npair_concave hx hy ht]

end

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {L : ℕ} {E : C}

structure FlatPacket (N : ℕ) (c d R : ℝ) (Z : WordFamily L E) : Prop where
  l2 : ∀ n, (Z n).L2
  size : ∀ n ≤ N, (Z n).nd2 0 ≤ R
  norm : ∀ n ≤ N, |(Z n).nd2 0 ^ 2 - n*c| ≤ d
  nested : ∀ n m, n ≤ m → m ≤ N → ∀ e : Fin n ↪ Fin m,
    (Z m).nd2 (place e (Z n)) ^ 2 ≤ ((m:ℝ)-n)*c
  ortho : ∀ n, n < N →
    (place (Fin.castAddEmb 1) (Z n)).npair (place (Fin.natAddEmb n) (Z 1)) ≤ d

namespace FlatPacket

variable {N n m : ℕ} {c d R : ℝ} {Z : WordFamily L E}
    (h : FlatPacket N c d R Z)
include h

theorem d_nonneg : 0 ≤ d :=
  (abs_nonneg _).trans (h.norm 0 (Nat.zero_le _))

theorem r_nonneg : 0 ≤ R :=
  (nd2_nonneg ..).trans (h.size 0 (Nat.zero_le _))

theorem length (hn : n ≤ m) (hm : m ≤ N) (e : Fin n ↪ Fin m) :
    n*c - d ≤ (Z m).npair (place e (Z n)) := by
  have a := h.nested _ _ hn hm e
  rw [nd2_sq (h.l2 _) (l2_place e (h.l2 _)), npair_place,
    ← nd2_zero_sq, ← nd2_zero_sq] at a
  linarith [(abs_le.mp (h.norm _ hm)).1, (abs_le.mp (h.norm _ (hn.trans hm))).1]

theorem sum_error (hn : n+m ≤ N) :
    (front Z n m + back Z n m).nd2 (Z (n+m)) ^ 2 ≤
      2 * (m*c) + d -
        2 * ((Z (n+m)).npair (back Z n m) - (front Z n m).npair (back Z n m)) := by
  rw [front_eq, back_eq]
  apply (add_error (l2_place _ (h.l2 _)) (l2_place _ (h.l2 _)) (h.l2 _)).trans
  rw [nd2_place_zero]
  have t := h.nested _ _ (Nat.le_add_right n m) hn (Fin.castAddEmb m)
  push_cast at t
  linarith [(abs_le.mp (h.norm m (by omega))).2]

theorem last (hn : n < N) :
    (front Z n 1 + back Z n 1).nd2 (Z (n+1)) ≤ Real.sqrt (5*d) := by
  apply Real.le_sqrt_of_sq_le
  apply (h.sum_error hn).trans
  rw [front_eq, back_eq]
  linarith [h.length (Nat.le_add_left 1 n) hn (Fin.natAddEmb n), h.ortho _ hn]

theorem last_gain (hn : n < N)
    (e : Fin (n+1) ↪ Fin m) {T : WordScore L m E} (ht : T.L2) (hr : T.nd2 0 ≤ R) :
    (place ((Fin.castAddEmb 1).trans e) (Z n)).npair T +
      (place ((Fin.natAddEmb n).trans e) (Z 1)).npair T ≤
    (place e (Z (n+1))).npair T + Real.sqrt (5*d) * R := by
  have x := l2_place ((Fin.castAddEmb 1).trans e) (h.l2 n)
  have y := l2_place ((Fin.natAddEmb n).trans e) (h.l2 1)
  refine (npair_concave x y ht).trans ?_
  rw [← sub_le_iff_le_add']
  refine ((abs_le.mp (abs_npair_sub_le (x.add y) (l2_place e (h.l2 _)) ht)).2).trans ?_
  rw [place_trans, place_trans, ← place_add, nd2_place, ← front_eq, ← back_eq]
  exact mul_le_mul (h.last hn) hr (nd2_nonneg ..) (Real.sqrt_nonneg _)

private theorem aux_gain (hn : n+m ≤ N) {i} (hi : i ≤ m) :
    (front Z n m).npair (back Z n m) + i * (c - d - Real.sqrt (5*d)*R) ≤
      (place (Fin.castLEEmb (Nat.add_le_add_left hi n)) (Z (n+i))).npair (back Z n m) := by
  rw [front_eq, back_eq]
  induction i with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    exact le_rfl
  | succ i ih =>
    let e : Fin (n+i+1) ↪ Fin (n+m) := Fin.castLEEmb (by omega)
    let f := (Fin.natAddEmb i).trans (Fin.castLEEmb hi)
    have g := h.last_gain (by omega) e (l2_place (Fin.natAddEmb n) (h.l2 m))
      (by rw [nd2_place_zero]; exact h.size _ (by omega))
    have right : (Fin.natAddEmb (n+i)).trans e = f.trans (Fin.natAddEmb n) :=
      DFunLike.ext _ _ (fun j => Fin.ext (Nat.add_assoc n i j.val))
    have left : (Fin.castAddEmb 1).trans e = Fin.castLEEmb (by omega) := rfl
    rw [left, right, place_trans, npair_place, npair_comm _ (Z m)] at g
    have l := h.length (by omega) (by omega) f
    rw [Nat.cast_succ]
    rw [Nat.cast_one] at l
    change _ ≤ (place e (Z (n+i+1))).npair _
    linarith [ih (by omega)]

theorem add (hn : n+m ≤ N) :
    (front Z n m + back Z n m).nd2 (Z (n+m)) ≤
      Real.sqrt (d + 2*N*(d + Real.sqrt (5*d)*R)) := by
  apply Real.le_sqrt_of_sq_le
  refine (h.sum_error hn).trans ?_
  have g := h.aux_gain hn (le_refl m)
  rw [show Fin.castLEEmb (le_refl (n+m)) = .refl _ from rfl, place_refl] at g
  have t := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ N by exact_mod_cast (show m ≤ N by omega))
    (add_nonneg h.d_nonneg (mul_nonneg (Real.sqrt_nonneg (5*d)) h.r_nonneg))
  linarith

end OAI.NumberTheory.Langlands.Separation.FlatPacket
