module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Port.Buoy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Tracks

/-!
# High meshes and marker lines
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Whirl Sight Sparse Restr Real Incidence

namespace Port

open Langlands

variable {p : ℕ} [Fact p.Prime] {K₀ K : GField} {ε δ L : ℝ} {m z : ℕ}
variable (P : Port p K₀ K ε δ L m)

/-- High mesh on a buoy. -/
def arm (z : ℕ) (S : Finset K.G) := launch S L (y p z) P.n

namespace Buoy

variable {P} {S : Finset K.G} (h : P.Buoy z S)
include h

lemma sheet : ∃ j, (P.arm z S).Sheet P.placeOf.phaseData P.residue j := by
  obtain ⟨j, hj⟩ := h.regular
  exact ⟨_, sheet_launch _ _ _ _ hj
    (lt_of_lt_of_le (by norm_num) P.placeOf.phaseData_valid.L_bound)
    P.residue_span (P.fine.trans (by norm_num)) P.pos⟩

lemma order_eq :
    (P.arm z S).highOrd (H m) = (H m * (K₀.d / L)) * U p z ^ 4 := by
  rw [arm, Side.highOrd, Side.horiz, Side.density, span_launch, K.card_G]
  change H m / (L * (S.card / (K.d : ℝ))) = _
  rw [h.card]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

lemma ordered : Ordered p m z ((P.arm z S).highOrd (H m)) := by
  rw [h.order_eq]
  have low : 1 ≤ H m * (K₀.d / L) := by
    rw [← mul_div_assoc, one_le_div P.pos_L]
    exact (P.L_le.trans P.permit_m.T_H).trans
      (le_mul_of_one_le_right P.permit_m.H_pos.le (by exact_mod_cast K₀.d_pos))
  refine ⟨le_mul_of_one_le_left (pow_nonneg U_pos.le _) low,
    mul_le_mul_of_nonneg_right ?_ (pow_nonneg U_pos.le _)⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left (P.ratio_le.trans P.permit_m.T_H) P.permit_m.H_pos.le

lemma fits (hz : Permit p L m z) : Sparse.Fits (T m) (H m) (exp (T m)) (P.arm z S) := by
  refine ⟨?_, neg_nonpos.mpr y_nonneg, h.ordered.one, hz.u_short h.ordered,
    ?_, fine_launch _ _ _ _ P.fine, ?_⟩
  · change - T m ≤ - y p z - L
    linarith only [hz.band]
  · change _ ≤ exp (- -y p z)
    rw [neg_neg]
    exact hz.fits h.ordered
  · simpa using P.count.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

end Buoy

/-- A fleet of markers, all rotations. -/
structure Fleet (z : ℕ) (a : K₀.G) (w : ℝ) where
  batch : Shares.{0}
  total : batch.total = 1
  line : Line K.G w batch
  ordered (j) : Ordered p m z (line.mark j).order
  left (j) : -y p z - L ≤ (line.mark j).left
  coarse (j) : GField.res P.le (line.mark j).label = a
  S : Gp p → Finset K.G
  buoy (g) : P.Buoy z (S g)
  e g : batch ≃ (P.arm z (S g)).Vert
  tracks (g) : Tracks w (P.arm z (S g)) (line.shift 0 (sail K g)) (e g)

theorem fleet [LocalContactSum] (hz : z ≤ m) (a : K₀.G) {w} (hw : w = H m) :
    Nonempty (P.Fleet z a w) := by
  subst w
  obtain ⟨S,h,c⟩ := P.buoy hz a
  obtain ⟨_, s⟩ := h.sheet
  let N : ℕ+ := ⟨P.n * S.card, mul_pos P.pos s.good.labels.card_pos⟩
  obtain ⟨line, e, t⟩ := exists_tracks_launch P.permit_m.H_pos N rfl s.good s.fine
  have family (g : Gp p) :
      ∃ d, Tracks (H m) (P.arm z (S.leftMul (sail K g))) (line.shift 0 (sail K g)) d := by
    have h := t.shift_launch 0 (sail K g)
    rw [add_zero] at h
    exact h
  choose d hd using family
  refine ⟨⟨_, Shares.total_uniform N, line, ?_, ?_, fun j => c _ (t.label_mem j),
    _, h.shift, d, hd⟩⟩
  · intro j
    rw [t.order]
    exact h.ordered
  · intro j
    rw [t.left]
    exact (s.good.partition.le (e j).1).1

end Port
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
