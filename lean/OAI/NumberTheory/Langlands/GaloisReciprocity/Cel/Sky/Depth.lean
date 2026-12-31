module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Predict
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Aperture inequalities inside one outcome
-/
@[expose] public section

noncomputable section

open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

variable {A : Amp} {I T : Type}
variable [Fintype I] [Fintype T] {r : Rig A I T} {P : Projection A I T}


lemma dif_nonneg (a b : Level A) : 0 ≤ dif a b := le_max_right ..

lemma dif_le (a b : Level A) : dif a b ≤ A.val :=
  max_le ((sub_le_self _ b.2.1).trans a.2.2) A.pos.le

lemma dif_zero (a b : Level A) (hab : a ≤ b) : dif a b = 0 :=
  max_eq_right (sub_nonpos.mpr hab)

lemma dif_min (a b : Level A) : dif a b = a.1 - (a ⊓ b).1 := by
  rcases le_total a b with hab | hab
  · rw [inf_eq_left.mpr hab, sub_self, dif_zero _ _ hab]
  rw [inf_eq_right.mpr hab, dif, max_eq_left (sub_nonneg.mpr (show b.1 ≤ a.1 from hab))]

omit [Fintype I] in
lemma Rig.Rpos (r : Rig A I T) : 0 < r.R := lt_of_lt_of_le zero_lt_one r.one_le

omit [Fintype I] in
lemma Rig.bounds (r : Rig A I T) (i j : I) (x y) :
    0 ≤ r.bottom i j x y ∧ r.bottom i j x y ≤ r.ceiling i j x y ∧
    r.ceiling i j x y ≤ r.long := by
  have ha := r.pos i j
  have hi := dif_nonneg (x i) (y i)
  have hj := dif_nonneg (y j) (x j)
  have hr := r.Rpos
  have he : r.α i j ≤ r.R * r.α i j := le_mul_of_one_le_left ha.le r.one_le
  refine ⟨le_max_right .., max_le ?_ ?_, ?_⟩
  · refine le_trans (sub_le_self _ (by positivity)) ?_
    exact mul_le_mul (le_add_of_nonneg_left hi) he ha.le (add_nonneg hi hj)
  · unfold Rig.ceiling; positivity
  · exact (mul_le_mul_of_nonneg_right (add_le_add (dif_le _ _) (dif_le _ _)) (by positivity)).trans
      (r.deep i j)

/-- Rate increment on leg i. -/
def Projection.jump (P : Projection A I T) (o) (i : I) (a b : Level A) :=
  P.pace o (ping i a) - P.pace o (ping i (a ⊓ b))

private lemma step {U : Room} {a b : U.U} (hle : a ≤ b) (z : U.U) :
    rk (a ⊔ b ⊓ z) = rk a + rk (b ⊓ z) - rk (a ⊓ z) := by
  rw [← U.ranked.rk_sup_add_rk_inf, ← inf_assoc, inf_eq_left.mpr hle]; ring

namespace ReadsArc

variable (h : ReadsArc r P)
include h

lemma pace_diff {i : I} {x y} (hx : Spots i x y) (o) :
    P.pace o x - P.pace o (x ⊓ y) = P.jump o i (x i) (y i) := by
  rw [h.rate_ping o x, h.rate_ping o (x ⊓ y), ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rfl
  · intro j _ hj
    rw [Pi.inf_apply, inf_eq_left.mpr (hx j hj), sub_self]
  · simp

lemma jump_nonneg (o i a b) : 0 ≤ P.jump o i a b := by
  apply sub_nonneg.mpr (h.rate_mono _ ?_)
  intro k; by_cases e : k = i <;> simp [ping, e]

lemma rise_split {x y} {d H} (hd : 0 ≤ d) (hH : d ≤ H) (o) (hle : y ≤ x) :
    rk ((P.s H (white y) ⊔ P.s H (white x) ⊓ P.low H d) ⊓ P.frame H o) =
      rk (P.f H o y) + d * (P.pace o x - P.pace o y) := by
  have hh := hd.trans hH
  let Z := P.s H (white y) ⊔ P.s H (white x) ⊓ P.low H d
  refine Eq.symm (exhaust (X := fun o => rk (P.f H o y) + d * (P.pace o x - P.pace o y))
    (Y := fun o => rk (Z ⊓ P.frame H o)) ?_ ?_ o)
  · intro s
    rw [mul_sub, ← h.rate_length hd, ← h.rate_length hd, ← h.low_f hd hH, ← h.low_f hd hH,
      ← add_sub_assoc, ← step (h.f_mono hh s hle)]
    exact rk_mono (le_inf
      (sup_le_sup inf_le_left (inf_le_inf inf_le_left le_rfl))
      (sup_le inf_le_right (inf_le_left.trans inf_le_right)))
  · refine (h.direct hh Z).trans ?_
    rw [step (h.mono hh (white_mono hle)), h.low_s hd hH, h.low_s hd hH,
      Finset.sum_add_distrib, h.splits hh, ← Finset.mul_sum, Finset.sum_sub_distrib,
      h.rate_sum, h.rate_sum, h.size hd, h.size hd, r.mass_white, r.mass_white]
    exact le_of_eq (by ring)

lemma cost_pair {H} (hH : r.long ≤ H) (o) {i j : I} (hij : i ≠ j)
    {x y} (hx : Spots i x y) (hy : Spots j y x) :
    (dif (y j) (x j) * r.α i j - dif (x i) (y i) * (r.R*r.α i j)) *
       P.jump o i (x i) (y i) ≤ P.cost H o x y ∧
    P.cost H o x y ≤
     ((dif (x i) (y i) + dif (y j) (x j)) * (r.R*r.α i j)) * P.jump o i (x i) (y i) := by
  have hh := r.long_pos.le.trans hH
  obtain ⟨lo, hi⟩ := h.depth hH hij hx hy
  obtain ⟨b, bc, c⟩ := r.bounds i j x y
  have rewrite : P.f H o x ⊓ P.f H o y = (P.s H (white x) ⊓ P.s H (white y)) ⊓ P.frame H o := by
    unfold Projection.f; rw [inf_inf_inf_comm, inf_idem]
  unfold Projection.cost
  rw [rewrite]
  have le := h.mono hh (white_mono (inf_le_left (a := x) (b := y)))
  have le' := h.mono hh (white_mono (inf_le_right (a := x) (b := y)))
  constructor
  · have hc := mul_le_mul_of_nonneg_right (show _ ≤ r.bottom i j x y from le_max_left ..)
      (h.jump_nonneg o i (x i) (y i))
    refine hc.trans ?_
    rw [← h.pace_diff hx, le_sub_iff_add_le', ← h.rise_split b (bc.trans (c.trans hH)) o inf_le_left]
    exact rk_mono (inf_le_inf (le_inf (sup_le le inf_le_left) (sup_le le' lo)) le_rfl)
  · change _ ≤ r.ceiling i j x y * _
    rw [← h.pace_diff hx, sub_le_iff_le_add', ← h.rise_split (b.trans bc) (c.trans hH) o inf_le_left]
    apply rk_mono (inf_le_inf _ le_rfl)
    rw [inf_comm _ (P.low ..), ← sup_inf_assoc_of_le _ le]
    exact le_inf hi inf_le_left

end ReadsArc

lemma dif_chain {a b c : Level A} (lo : a ⊓ b ≤ c) (hi : c ≤ a) :
    dif c b + dif a (c ⊔ b) = dif a b ∧
    dif b c = dif b a ∧ dif (c ⊔ b) a = dif b a := by
  rcases le_total a b with l|l
  · rw [inf_eq_left.mpr l] at lo
    rw [hi.antisymm lo, sup_eq_right.mpr l, dif_zero _ _ l]
    simp
  · rw [inf_eq_right.mpr l] at lo
    rw [sup_eq_left.mpr lo, dif_zero _ _ lo, dif_zero _ _ l, dif_zero _ _ hi]
    simp only [dif_min, inf_eq_right.mpr lo, inf_eq_right.mpr hi, inf_eq_right.mpr l]
    exact ⟨by ring, trivial, trivial⟩

lemma clash_chain (d : I → I → ℝ) {x y z : I → Level A} (lo : x ⊓ y ≤ z) (hi : z ≤ x) :
    clash d z y + clash d x (z ⊔ y) = clash d x y := by
  have h (i) := dif_chain (show x i ⊓ y i ≤ z i from lo i) (hi i)
  unfold clash
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Pi.sup_apply, Pi.sup_apply, (h j).2.1, (h j).2.2, ← (h i).1]
  ring

lemma ReadsArc.cost_chain (h : ReadsArc r P) {H} (hH : r.long ≤ H) (o)
    {x y z} (lo : x ⊓ y ≤ z) (hi : z ≤ x) :
    P.cost H o z y + P.cost H o x (z ⊔ y) = P.cost H o x y := by
  symm
  refine exhaust (X := fun o => P.cost H o x y)
    (Y := fun o => P.cost H o z y + P.cost H o x (z ⊔ y)) ?_ ?_ o
  · intro k
    have m := h.f_mono (r.long_pos.le.trans hH) k
    unfold Projection.cost
    rw [show z ⊓ y = x ⊓ y from le_antisymm (inf_le_inf hi le_rfl) (le_inf lo inf_le_right),
      show x ⊓ (z ⊔ y) = z by rw [inf_sup_left, inf_eq_right.mpr hi, sup_eq_left.mpr lo]]
    have le : P.f H k z ⊔ P.f H k x ⊓ P.f H k y ≤
        P.f H k x ⊓ P.f H k (z ⊔ y) :=
      sup_le (le_inf (m hi) (m le_sup_left)) (inf_le_inf le_rfl (m le_sup_right))
    have e := rk_sup_add_rk_inf (P.f H k z) (P.f H k x ⊓ P.f H k y)
    rw [← inf_assoc, inf_eq_left.mpr (m hi)] at e
    linarith [rk_mono le]
  · rw [Finset.sum_add_distrib, h.cost_sum hH, h.cost_sum hH, h.cost_sum hH, clash_chain _ lo hi]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
