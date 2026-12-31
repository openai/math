module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Counters
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Slots
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Turns.Cascade

/-!
# Packing orthogonal summands on a board
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open Langlands

section

variable {R S : Type*} [NonUnitalRing R] [MetricSpace S] [Zero S] [CAT0Cone S]

lemma combine (P : SplitBook R S) {I : Type*} (s : Finset I) (f : I → R)
    (idem : ∀ i, IsIdempotentElem (f i)) (orth : Pairwise (fun i j => f i * f j = 0)) :
    IsIdempotentElem (∑ i ∈ s, f i) ∧
      P.rk (∑ i ∈ s, f i) = ∑ i ∈ s, P.rk (f i) ∧
      ∀ x, ∑ i ∈ s, pairing (P.pos (f i)) x ≤ pairing (P.pos (∑ i ∈ s, f i)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsIdempotentElem]
  | @insert i s hi ih =>
    rcases ih with ⟨idem', eq, bound⟩
    simp only [Finset.sum_insert hi]
    have ne (j) (hj : j ∈ s) : i ≠ j := by rintro rfl; contradiction
    have l : f i * (∑ j ∈ s, f j) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => orth (ne j hj)
    have r : (∑ j ∈ s, f j) * f i = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => orth (ne j hj).symm
    rw [P.rk_add (idem i) idem' l r, eq, P.pos_add (idem i) idem' l r]
    exact ⟨(idem i).add_of_orth idem' l r, rfl, fun x =>
      (add_le_add le_rfl (bound x)).trans (pairing_coneAdd_ge ..)⟩

end

open Langlands.PageMatrix _root_.Filter

namespace Run

def full (t : Run) : t.Bits where
  count n := (t.s n).b
  le _ := le_rfl

lemma full_val (t : Run) : t.full.val = 1 := by
  apply tendsto_nhds_unique t.full.tendsto_val
  have hp (n) : 0 < ((t.s n).b : ℝ) := Nat.cast_pos.mpr (t.s n).b_pos
  simpa only [full, div_self (hp _).ne'] using
    (tendsto_const_nhds (x := (1 : ℝ)) (f := t.u.f))

end Run

lemma diag_sum {R K : Type*} [Ring R] [Fintype K] [DecidableEq K] (r : R) :
    diagConst r = ∑ i : K, Matrix.single i i r := by
  ext
  simp [diagConst, Matrix.diagonal_apply, Matrix.single_apply, Matrix.sum_apply, ite_and]

namespace Board.Sound
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {B : Blocks p}
  {t : Run} {J : ℕ} {ρ : Reel} {D : Board A B t J ρ} (s : D.Sound)
  {K : Type} [Fintype K] [DecidableEq K]
include s

lemma pref_full : D.pref t.full = 1 := by
  have e : D.jack t.full = 1 := by
    simp only [jack, Run.full, Nat.sub_self, pow_zero]
    exact map_one _
  simpa only [e, mul_one] using s.pref_jack t.full

lemma single_idem (i) (d) :
    IsIdempotentElem (Matrix.single (i : B.Ax J) i (D.pref d)) := by
  rw [IsIdempotentElem, Matrix.single_mul_single_same, (s.pref_idem d).eq]

lemma pref_diag (l d) (i : K ↪ B.Ax J) :
    (D.read l).rk (paste i i (diagConst (D.pref d))) = Fintype.card K * d.val ∧
      ∀ x,
        ∑ a, pairing ((D.read l).pos (Matrix.single (i a) (i a) (D.pref d))) x ≤
        pairing ((D.read l).pos (paste i i (diagConst (D.pref d)))) x := by
  rw [diag_sum, paste_sum]
  simp only [paste_single]
  obtain ⟨-, eq, bound⟩ := combine (D.read l) Finset.univ
    (fun a => Matrix.single (i a) (i a) (D.pref d))
    (fun _ => s.single_idem ..)
    (fun _ _ h => Matrix.single_mul_single_of_ne _ _ _ _ (i.injective.ne h) _)
  rw [eq]
  exact ⟨by simp [s.pref_rank], bound⟩

lemma rank_full (l) (i : K ↪ B.Ax J) :
    (D.read l).rk (paste i i 1) = Fintype.card K := by
  simpa [s.pref_full, t.full_val, diagConst] using (s.pref_diag l t.full i).1

lemma rank_pad (l) : (D.read l).rk D.pad = B.s + 1 := by
  simp [D.pad_paste, s.rank_full, Blocks.U, Blocks.Y]

lemma rank_yHead (l) : (D.read l).rk D.yHead = B.s * t.yBits.val := by
  let y := paste (B.iy J) (B.iy J) (diagConst (D.pref t.yBits))
  have iy : IsIdempotentElem y := paste_idem _ (diag_idem (s.pref_idem _))
  rw [← (D.read l).pos_norm s.yHead_idem.vreg,
    Turns.same_pos (D.read l) (a := D.yHead) (b := y)
      (by simp [yHead, y, s.y_pref]) (by simp [yHead, y, s.pref_y]),
    (D.read l).pos_norm iy.vreg]
  simpa [Blocks.Y] using (s.pref_diag l t.yBits (B.iy J)).1

lemma rank_yTail (l) : (D.read l).rk D.yTail = B.s * (1 - t.yBits.val) := by
  have e := (D.read l).rk_add s.yHead_idem s.yTail_idem
    (by simp [yHead, yTail, mul_sub, s.y_idem.eq])
    (by simp [yHead, yTail, sub_mul, s.y_idem.eq])
  rw [s.rank_yHead] at e
  conv_lhs at e =>
    rw [yHead, yTail, ← paste_add, add_sub_cancel, s.rank_full]
  simp only [Blocks.Y, Fintype.card_fin] at e
  linarith only [e]

lemma rank_topOp (l) :
    (D.read l).rk D.topOp = Static.value (t := t) B .suffix := by
  rw [topOp, (D.read l).rk_add D.pad_idem s.yTail_idem
      ((B.apart_uy J).paste_mul ..) ((B.apart_yu J).paste_mul ..),
    s.rank_pad, s.rank_yTail]
  rfl

lemma pack (d : t.Bits) (l : ρ.L) :
    ∃ y : D.S, dist y 0 ^ 2 = Static.value (t := t) B .suffix + J * d.val ∧
      ∀ x, pairing x (D.staticRay l .suffix) + ∑ a, pairing x (D.cell l d a) ≤ pairing x y := by
  let z := paste (B.iz J) (B.iz J) (diagConst (D.pref d))
  have hz : IsIdempotentElem z := paste_idem _ (diag_idem (s.pref_idem _))
  have tz : D.topOp * z = 0 := by
    simp [topOp, D.pad_paste, yTail, z, add_mul, Apart.paste_mul]
  have zt : z * D.topOp = 0 := by
    simp [topOp, D.pad_paste, yTail, z, mul_add, Apart.paste_mul]
  obtain ⟨eq, bound⟩ := s.pref_diag l d (B.iz J)
  refine ⟨(D.read l).pos (D.topOp + z), ?_, fun x => ?_⟩
  · rw [(D.read l).pos_norm (s.topOp_idem.add_of_orth hz tz zt).vreg,
      (D.read l).rk_add s.topOp_idem hz tz zt, s.rank_topOp]
    congr 1
    simpa using eq
  · simp only [pairing_comm x]
    rw [(D.read l).pos_add s.topOp_idem hz tz zt]
    exact (add_le_add le_rfl (bound x)).trans (pairing_coneAdd_ge ..)

lemma cell_static (l l') (d : t.Bits) (a : Fin J) :
    D.cell l d a = D.cell l' d a :=
  (s.static l l' _ (s.single_idem _ _).vreg (by
    intro i j
    rw [Matrix.single_apply]
    split
    · exact s.pref_mem d
    · exact D.plain.zero_mem)).1

end Board.Sound

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
