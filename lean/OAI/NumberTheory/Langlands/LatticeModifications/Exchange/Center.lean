module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Probe

/-!
# The exchange center

The ideal of the incidence center is invariant under changes
of frames (`invariant`), and also under reversal (`center_rev`).
Both hold over arbitrary rings; equivalently one can check whether
the center ideal vanishes.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)
open Step
open scoped Matrix

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]
  (x y : Step n E)

def InCenter (g : Gauge n E R) : Prop :=
  ∀ i, x.blockPred y.factor y.down i → probe y g i = 0

lemma test_center {t} {g : Gauge n E R} (f : R →+* S) :
    center x y t g ≤ RingHom.ker f ↔ f t = 0 ∧ InCenter x y (Gauge.map f g) := by
  simp [center, Ideal.span_le, Set.subset_def, InCenter, probe_map]

lemma test_quotient (t) (g : Gauge n E R) :
    let f := Ideal.Quotient.mk (center x y t g)
    f t = 0 ∧ InCenter x y (Gauge.map f g) :=
  (test_center ..).mp (by simp)

variable {x y}

lemma lens_first (hy : y.rank = 1) (Q : y.Edge (0:R)) (j) (hj : y.zeroIdx ≠ j) :
    lens y Q.src y.zeroIdx j = 0 := by
  have k := blockPred_one hy
  cases e : y.down <;> simp only [e, blockPred] at k
  · rw [lens_apply, e]
    exact zero_dvd_iff.mp (Q⁻¹.across.dvd_src _ (not_not.mp (mt (k j).mp (Ne.symm hj)))
      ((k _).mpr rfl))
  · rw [lens_apply, e]
    exact zero_dvd_iff.mp (Q.across.dvd_src _ ((k _).mpr rfl) (mt (k j).mp (Ne.symm hj)))

lemma lens_last (P : x.Edge (0:R)) {i j}
    (hi : ¬ x.blockPred y.factor y.down i) (hj : x.blockPred y.factor y.down j) :
    lens y P.dst i j = 0 := by
  cases e : y.down <;> rw [e] at hi hj
  · rw [lens_apply, e]
    exact zero_dvd_iff.mp (P⁻¹.across.dvd_dst _ hj (not_not.mp hi))
  · rw [lens_apply, e]
    exact zero_dvd_iff.mp (P.across.dvd_dst _ hi hj)

lemma InCenter.edge (hy : y.rank = 1) (P : x.Edge (0:R)) (Q : y.Edge (0:R))
    {g g'} (e : P.dst * g = g' * Q.src) (h : InCenter x y g) :
    InCenter x y g' := by
  intro i hi
  have e' : g'⁻¹ = Q.src * (g⁻¹ * (P⁻¹).dst) := by
    rw [map_inv, ← mul_inv_rev, e, mul_inv_rev, mul_inv_cancel_left]
  rw [← lens_probe, e', map_mul, map_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : y.zeroIdx = j
  · subst j
    rw [Matrix.mul_apply]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [lens_probe]
    by_cases hk : x.blockPred y.factor y.down k
    · rw [h _ hk, zero_mul]
    · rw [lens_last _ hk hi, mul_zero]
  · rw [lens_first hy _ _ hj, zero_mul]

lemma center_le (hy : y.rank = 1) {t γ α : R} (hg : t ∣ γ) (ha : t ∣ α)
    (P : x.Edge γ) (Q : y.Edge α) {g g'} (e : P.dst * g = g' * Q.src) :
    center x y t g' ≤ center x y t g := by
  obtain ⟨ht, h⟩ := test_quotient x y t g
  let f := Ideal.Quotient.mk (center x y t g)
  have hz {z} (hz : t ∣ z) : f z = 0 := by
    obtain ⟨w, rfl⟩ := hz
    rw [map_mul, show f t = 0 from ht, zero_mul]
  rw [← (show RingHom.ker f = center x y t g from Ideal.mk_ker), test_center]
  exact ⟨ht, h.edge hy (Edge.map f (hz hg) P) (Edge.map f (hz ha) Q)
    (by simpa using congrArg (Gauge.map f) e)⟩

public theorem invariant : Invariant := by
  intro n E R _ x y hy t γ α hg ha P Q g g' e
  refine le_antisymm (center_le hy hg ha P⁻¹ Q⁻¹ ?_) (center_le hy hg ha P Q e)
  rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]

section

variable (hx : x.rank = 1) (hy : y.rank = 1) {g : Gauge n E R}
include hx

lemma center_same (e : x.down = y.down) :
    InCenter x y g ↔ y.factor = x.factor → probe y g x.zeroIdx = 0 := by
  simp [InCenter, ← e, blockPred_down_iff, hx]
  constructor
  · intro h he; exact h _ he rfl
  · intro h i he hi; rw [show i = x.zeroIdx from Fin.ext hi]; exact h he

lemma pred_diff (e : x.down ≠ y.down) (i) :
    x.blockPred y.factor y.down i ↔ (y.factor = x.factor → i ≠ x.zeroIdx) := by
  have k : x.blockPred y.factor y.down i ↔ ¬ x.blockPred y.factor x.down i := by
    revert e
    cases x.down <;> cases y.down <;> simp [blockPred]
  rw [k, blockPred_down_iff, hx]; simp [Fin.ext_iff, zeroIdx]

lemma center_diff (e : x.down ≠ y.down) (hf : x.factor = y.factor) :
    InCenter x y g ↔ ∀ i, i ≠ y.zeroIdx → lens y g⁻¹ y.zeroIdx i = 0 := by
  simp only [InCenter, pred_diff hx e, lens_probe]
  simp only [show x.zeroIdx = y.zeroIdx from Fin.ext rfl, hf, forall_const]

include hy

lemma InCenter.rev_same (e : x.down = y.down) (h : InCenter x y g) :
    InCenter y.rev x.rev g⁻¹ := by
  rw [center_same hx e] at h
  rw [center_same (x := y.rev) hy (by simp [e])]
  intro hf
  replace hf : x.factor = y.factor := hf
  have h' := h hf.symm
  rw [probe] at h' ⊢
  cases ey : y.down <;> simp [e, ey, hf] at h' ⊢ <;> exact h'

omit hx hy in
lemma reflect_row (A B : Matrix (Fin n) (Fin n) R) (j : Fin n)
    (e : A * B = 1) (h : ∀ i, i ≠ j → A j i = 0) :
    ∀ i, i ≠ j → B j i = 0 := by
  have k (t) : A j j * B j t = if j = t then 1 else 0 := by
    have e' := congrArg (· j t) e
    change (A * B) j t = (1 : Matrix _ _ _) j t at e'
    rwa [Matrix.one_apply, Matrix.mul_apply, Fintype.sum_eq_single j
      (fun i hi => by rw [h i hi, zero_mul])] at e'
  intro i hi
  have u := k j
  rw [ite_eq_left rfl, mul_comm] at u
  rw [← one_mul (B j i), ← u, mul_assoc, k, ite_eq_right (Ne.symm hi), mul_zero]

lemma InCenter.rev_diff (e : x.down ≠ y.down) (h : InCenter x y g) :
    InCenter y.rev x.rev g⁻¹ := by
  by_cases hf : x.factor = y.factor
  · have hd : x.rev.down = y.down := by simp; revert e; cases x.down <;> cases y.down <;> simp
    rw [center_diff hx e hf] at h
    rw [center_diff (x := y.rev) (y := x.rev) hy (by simpa using Ne.symm e) hf.symm, inv_inv]
    have el : lens x.rev g = lens y g := by rw [lens_apply, lens_apply, hd]; simp [hf]
    rw [el, show x.rev.zeroIdx = y.zeroIdx from Fin.ext rfl]
    exact reflect_row _ _ _ (by rw [← map_mul, inv_mul_cancel, map_one]) h
  have z (i) : probe y g i = 0 :=
    h i ((pred_diff hx e _).mpr (fun f => (hf f.symm).elim))
  have k := probe_dot y g y.zeroIdx
  simp [z] at k
  let := subsingleton_of_zero_eq_one k
  intro _ _; exact Subsingleton.elim ..

lemma center_rev_le (t) (g : Gauge n E R) :
    center y.rev x.rev t g⁻¹ ≤ center x y t g := by
  obtain ⟨ht, h⟩ := test_quotient x y t g
  let f := Ideal.Quotient.mk (center x y t g)
  rw [← (show RingHom.ker f = center x y t g from Ideal.mk_ker), test_center, map_inv]
  refine ⟨ht, ?_⟩
  by_cases e : x.down = y.down
  · exact h.rev_same hx hy e
  · exact h.rev_diff hx hy e

public lemma center_rev (t) (g : Gauge n E R) :
    center y.rev x.rev t g⁻¹ = center x y t g := by
  refine le_antisymm (center_rev_le hx hy t g) ?_
  simpa using center_rev_le (x := y.rev) (y := x.rev) hy hx t g⁻¹

end

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
