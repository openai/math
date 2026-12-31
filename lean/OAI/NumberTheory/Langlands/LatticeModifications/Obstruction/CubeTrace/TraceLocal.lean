module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lattice trace estimate, local step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace

open Finset

variable {ι L : Type*} [Fintype ι] [Lattice L]

/-- Bound a sum of coordinate displacements with one lattice witness for
each coordinate, all within one interval, all near maximizers.
Split the interval at one witness and induce the others. -/
private lemma slice {z : ι → L → ℝ} {r d : L → ℝ} {B : ℝ}
    (hz : ∀ i x y, z i (x ⊓ y) + z i (x ⊔ y) = z i x + z i y)
    (dn : ∀ x, 0 ≤ d x)
    (ds : ∀ x y, d (x ⊓ y) + d (x ⊔ y) ≤ d x + d y)
    (hB : 0 ≤ B)
    (h : ∀ x y, x ≤ y →
      ∑ i, |z i y - z i x| ≤ B * (r y - r x + d x + d y))
    (S : Finset ι) {a b : L} (hab : a ≤ b) (w : ι → L)
    (hwa : ∀ i, a ≤ w i) (hwb : ∀ i, w i ≤ b)
    (out : ∀ i ∉ S, w i = b)
    {D : ℝ} (da : d a ≤ D) (db : d b ≤ D) (dw : ∀ i, d (w i) ≤ D) :
    ∑ i, |z i (w i) - z i a| ≤ B * (r b - r a + 2 * D * 4 ^ S.card) := by
  classical
  induction S using Finset.induction_on generalizing a b w D with
  | empty =>
    rw [show w = fun _ => b from funext fun i => out i (by simp)]
    exact (h a b hab).trans (mul_le_mul_of_nonneg_left (by simp; linarith) hB)
  | @insert i S hi ih =>
    have dD := (dn a).trans da
    have hl := ih (D := D+D) (hwa i) (fun j => w j ⊓ w i)
      (fun j => le_inf (hwa j) (hwa i)) (fun _ => inf_le_right)
      (by
        intro j hj
        by_cases hij : j = i
        · simp [hij]
        · rw [out j (by simpa [hij] using hj), inf_eq_right.mpr (hwb i)])
      (by linarith) (by linarith [dw i])
      (fun j => by linarith only [ds (w j) (w i), dw j, dw i, dn (w j ⊔ w i)])
    let v j := if j = i then b else w j ⊔ w i
    have hr := ih (D := D+D) (hwb i) v
      (fun j => by unfold v; split; exact hwb i; exact le_sup_right)
      (fun j => by unfold v; split; exact le_rfl; exact sup_le (hwb j) (hwb i))
      (by
        intro j hj
        by_cases hij : j = i
        · simp [v, hij]
        · unfold v
          rw [ite_eq_right hij, out j (by simpa [hij] using hj), sup_eq_left.mpr (hwb i)])
      (by linarith [dw i]) (by linarith)
      (fun j => by
        unfold v
        split
        · linarith
        · linarith only [ds (w j) (w i), dw j, dw i, dn (w j ⊓ w i)])
    calc
      _ ≤ ∑ j, (|z j (w j ⊓ w i) - z j a| + |z j (v j) - z j (w i)|) := by
        refine sum_le_sum fun j _ => ?_
        unfold v
        split
        · next he => rw [he, inf_idem]; exact le_add_of_nonneg_right (abs_nonneg _)
        · apply le_trans _ (abs_add_le _ _)
          exact le_of_eq (congrArg _ (by linarith only [hz j (w j) (w i)]))
      _ ≤ _ := by
        rw [sum_add_distrib, card_insert_of_notMem hi, pow_succ]
        exact (add_le_add hl hr).trans (le_of_eq (by ring))

structure Deficit (d : L → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ d x
  approx : ∀ ε : ℝ, 0 < ε → ∃ x, d x ≤ ε
  submod : ∀ x y, d (x ⊓ y) + d (x ⊔ y) ≤ d x + d y

variable {d p m r : L → ℝ} {s P M : ℝ}

structure Strip (d p m r : L → ℝ) (s P M : ℝ) : Prop where
  base : Deficit d
  plus : Deficit p
  minus : Deficit m
  pe : ∀ x, p x = d x + P + s * r x
  me : ∀ x, m x = d x + M - s * r x
  mono : Monotone r
  step : 0 < s
  small : s ≤ 1/2

private lemma Strip.ends (b : Strip d p m r s P M) {ε : ℝ} (hε : 0 < ε) :
    ∃ x y, x ≤ y ∧ p x ≤ ε ∧ m y ≤ ε ∧
      d x + d y ≤ s * (r y - r x) + 4 * ε := by
  obtain ⟨u, hu⟩ := b.plus.approx (ε / 2) (by positivity)
  obtain ⟨v, hv⟩ := b.minus.approx (ε / 2) (by positivity)
  let x := u ⊓ v
  have hx : p x ≤ ε := by
    have hi := mul_le_mul_of_nonneg_left (b.mono (show x ≤ u from inf_le_left)) b.step.le
    have hg := b.minus.submod u v
    change m x + _ ≤ _ at hg
    linarith only [hu, hv, hi, hg, b.minus.nonneg (u ⊔ v), b.pe u, b.me u, b.pe x, b.me x]
  refine ⟨x, v, inf_le_right, hx, by linarith only [hv, hε], ?_⟩
  obtain ⟨z,hz⟩ := b.base.approx ε hε
  linarith only [hx, hv, hz, hε, b.pe x, b.me v, b.pe z, b.me z,
    b.plus.nonneg z, b.minus.nonneg z]

private lemma Strip.clip (b : Strip d p m r s P M)
    {ε : ℝ} (hε : 0 < ε) {x y : L} (xy : x ≤ y)
    (hx : p x ≤ ε) (hy : m y ≤ ε)
    (hw : d x ≤ s * (r y - r x) + 4 * ε)
    {f z : L → ℝ} {a : ℝ} (hf : Deficit f) (he : ∀ u, f u = d u + a - z u)
    (hp : ∀ u v, u ≤ v → |z v - z u| ≤ s * (r v - r u + p u + p v))
    (hm : ∀ u v, u ≤ v → |z v - z u| ≤ s * (r v - r u + m u + m v))
    (hd : ∀ u v, u ≤ v → |z v - z u| ≤ s * (r v - r u + d u + d v)) :
    ∃ w, x ≤ w ∧ w ≤ y ∧ a ≤ z w + 5 * ε ∧
      d w ≤ 32 * (s * (r y - r x) + ε) := by
  obtain ⟨t,ht⟩ := hf.approx ε hε
  let v := t ⊔ x
  have sp (w : ℝ) (hw : 0 ≤ w) : s * w ≤ w / 2 := by
    linarith only [mul_le_mul_of_nonneg_right b.small hw]
  have hv : f v ≤ 3 * ε := by
    change f (t ⊔ x) ≤ _
    linarith only [hf.submod t x, he (t ⊓ x), he x, b.pe (t ⊓ x), b.pe x,
      (abs_le.mp (hp (t ⊓ x) x inf_le_right)).1, ht, hx, hε,
      b.plus.nonneg (t ⊓ x), sp _ (b.plus.nonneg (t ⊓ x)), sp _ (b.plus.nonneg x)]
  let w := v ⊓ y
  have hf' : f w ≤ 5 * ε := by
    change f (v ⊓ y) ≤ _
    linarith only [hf.submod v y, he (v ⊔ y), he y, b.me (v ⊔ y), b.me y,
      (abs_le.mp (hm y (v ⊔ y) le_sup_right)).2, hv, hy, hε,
      b.minus.nonneg (v ⊔ y), sp _ (b.minus.nonneg (v ⊔ y)), sp _ (b.minus.nonneg y)]
  have xw : x ≤ w := le_inf le_sup_right xy
  have wy : w ≤ y := inf_le_right
  refine ⟨w, xw, wy, by linarith only [hf', he w, b.base.nonneg w], ?_⟩
  linarith only [hf.nonneg x, he x, hf', he w, hw, hε,
    mul_le_mul_of_nonneg_left (b.mono wy) b.step.le,
    mul_le_mul_of_nonneg_left (b.mono xy) b.step.le,
    (abs_le.mp (hd x w xw)).2, sp _ (b.base.nonneg x), sp _ (b.base.nonneg w)]

variable {z : ι → L → ℝ} {B : ℝ}

/-- Conditions on the gains under movements in a finite set of directions,
each with its own perturbed objective at the same `t`.
`B` incorporates the step size; `s` additionally incorporates diffuseness. -/
structure Rays (d p m r : L → ℝ) (s B : ℝ) (z : ι → L → ℝ) (S : Finset ι)
    (a : ι → ℝ) : Prop where
  shift : ∀ i ∈ S, Deficit (fun x => d x + a i - z i x)
  pBound : ∀ i u v, u ≤ v → |z i v - z i u| ≤ s * (r v - r u + p u + p v)
  mBound : ∀ i u v, u ≤ v → |z i v - z i u| ≤ s * (r v - r u + m u + m v)
  dBound : ∀ i u v, u ≤ v → |z i v - z i u| ≤ s * (r v - r u + d u + d v)
  modular : ∀ i x y, z i (x ⊓ y) + z i (x ⊔ y) = z i x + z i y
  diffuse : ∀ x y, x ≤ y →
      ∑ i, |z i y - z i x| ≤ B * (r y - r x + d x + d y)

private lemma Strip.rays (b : Strip d p m r s P M)
    {ε : ℝ} (hε : 0 < ε) {x y : L} (xy : x ≤ y)
    (hx : p x ≤ ε) (hy : m y ≤ ε)
    (hw : d x + d y ≤ s * (r y - r x) + 4 * ε)
    (hs : 64 * 4 ^ Fintype.card ι * s ≤ 1) (hB : 0 ≤ B)
    {S : Finset ι} {a : ι → ℝ}
    (rays : Rays d p m r s B z S a) :
    s * ∑ i ∈ S, (a i - z i x) ≤
      2 * B * (s * (r y - r x) + ε) + s * S.card * (5 * ε) := by
  classical
  let D := s * (r y - r x) + ε
  have h0 := mul_nonneg b.step.le (sub_nonneg.mpr (b.mono xy))
  have hD : 0 ≤ D := add_nonneg h0 hε.le
  have dx : d x ≤ 32 * D := by unfold D; linarith only [h0, hw, b.base.nonneg y, hε]
  have dy : d y ≤ 32 * D := by unfold D; linarith only [h0, hw, b.base.nonneg x, hε]
  have ex (i : ι) : ∃ w, x ≤ w ∧ w ≤ y ∧ (i ∈ S → a i ≤ z i w + 5 * ε) ∧ d w ≤ 32 * D := by
    by_cases hi : i ∈ S
    · obtain ⟨w,xw,wy,wa,dw⟩ := b.clip hε xy hx hy (by linarith only [hw,b.base.nonneg y])
        (rays.shift i hi) (z := z i) (a := a i) (fun _ => rfl)
        (rays.pBound i) (rays.mBound i) (rays.dBound i)
      exact ⟨w,xw,wy,fun _ => wa,dw⟩
    · exact ⟨x,le_rfl,xy,fun h => False.elim (hi h),dx⟩
  choose w wx wy wa dw using ex
  have hsum := slice rays.modular b.base.nonneg b.base.submod hB rays.diffuse univ xy w wx wy
    (by simp) dx dy dw
  rw [card_univ] at hsum
  have ht : ∑ i ∈ S, (a i - z i x) ≤
      B * (r y - r x + 2 * (32 * D) * 4 ^ Fintype.card ι) + S.card * (5 * ε) := by
    calc
      _ ≤ ∑ i ∈ S, (|z i (w i) - z i x| + 5 * ε) :=
        sum_le_sum fun i hi => by linarith only [wa i hi, le_abs_self (z i (w i) - z i x)]
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        exact add_le_add_left ((sum_le_sum_of_subset_of_nonneg
          (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans hsum) _
  have hf := mul_le_mul_of_nonneg_right hs (mul_nonneg hB hD)
  unfold D at ht hf
  exact (mul_le_mul_of_nonneg_left ht b.step.le).trans
    (by linarith only [hf, mul_nonneg hB hε.le])

/-- Trace strip bound. `W` can be a second difference in the price
(at `±2s` relative to the base price). -/
lemma Strip.trace_le (b : Strip d p m r s P M)
    {W : ℝ} (hW : ∀ x y, 2 * s * (r y - r x) ≤ W + d x + d y)
    (hs : 64 * 4 ^ Fintype.card ι * s ≤ 1) (hB : 0 ≤ B)
    {S : Finset ι} {a c : ι → ℝ}
    (ha : Rays d p m r s B z S a)
    (hc : Rays d p m r s B (fun i x => -z i x) S c) :
    s * ∑ i ∈ S, (a i + c i) ≤ 4 * B * W := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let C := 20 * B + 10 * s * S.card
  have hC : 0 ≤ C := by have := b.step; unfold C; positivity
  let ε := δ / (C + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have he : C * ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < C + 1)]
    linarith only [hδ]
  obtain ⟨x,y,xy,hx,hy,hw⟩ := b.ends hε
  have hi := b.rays hε xy hx hy hw hs hB ha
  have hj := b.rays hε xy hx hy hw hs hB hc
  have ht := mul_le_mul_of_nonneg_left
    (show s * (r y - r x) ≤ W + 4 * ε by linarith only [hW x y, hw]) hB
  unfold C at he
  rw [sum_sub_distrib] at hi hj
  rw [sum_neg_distrib] at hj
  rw [sum_add_distrib]
  linarith only [hi, hj, ht, he]

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace
