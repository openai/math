module

public import OAI.NumberTheory.Transcendence.Torsion.QZ

/-!
# Lifts of torsion labels, exact or rounded

Utility for stations and the clouds criteria of paper 1.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

namespace QZ

def rep (u : QZ) : ℚ := (AddCircle.equivIco (1:ℚ) 0 u).val

lemma rep_nonneg (u : QZ) : 0 ≤ rep u :=
  (AddCircle.equivIco (1:ℚ) 0 u).property.1

lemma rep_lt_one (u : QZ) : rep u < 1 :=
  (AddCircle.equivIco (1:ℚ) 0 u).property.2.trans_le (zero_add _).le

lemma norm_rep_lt_one (u : QZ) : ‖rep u‖ < 1 := by
  have h := (abs_of_nonneg (rep_nonneg u)) ▸ rep_lt_one u
  rw [← Rat.norm_cast_real, Real.norm_eq_abs]
  exact_mod_cast h

@[simp] lemma mk_rep (u : QZ) : mk (rep u) = u :=
  AddCircle.coe_equivIco

lemma rep_mk {x : ℚ} (hx : 0 ≤ x) (hx' : x < 1) : rep (mk x) = x :=
  AddCircle.equivIco_coe_of_mem ⟨hx, by simpa using hx'⟩

@[simp] lemma rep_zero : rep 0 = 0 := by simpa using rep_mk le_rfl zero_lt_one

@[simp] lemma rep_ofZMod {n : ℕ} [NeZero n] (r : ZMod n) :
    rep (ofZMod n r) = r.val / (n : ℚ) := by
  rw [ofZMod_apply]
  refine rep_mk (by positivity) ((div_lt_one (Nat.cast_pos.mpr (NeZero.pos n))).mpr ?_)
  exact_mod_cast r.val_lt

end QZ

namespace MumfordTate.L

/-- A bounded-complexity lift `d` of `u`, with rounding parameter `q`. Setting `q=0`
turns off rounding; otherwise `d` lies on the q-grid at distance ≤ A/q from a lift.
Such lifts add; the lift of zero can lie in only a short palette. -/
structure IsLift (A : ℝ) (q : ℕ) (u : QZ) (d : ℚ) : Prop where
  bound : ‖d‖ ≤ A
  exact' : q = 0 → QZ.mk d = u
  grid : q • QZ.mk d = 0
  near : ∃ x : ℚ, QZ.mk x = u ∧ (q:ℝ) * ‖d-x‖ ≤ A

namespace IsLift
variable {A B : ℝ} {q : ℕ} {u v : QZ} {d e : ℚ}

lemma nonneg (h : IsLift A q u d) : 0 ≤ A :=
  (norm_nonneg _).trans h.bound

lemma mono (h : IsLift A q u d) (hle : A ≤ B) : IsLift B q u d :=
  ⟨h.bound.trans hle, h.exact', h.grid,
    let ⟨x, hx, hx'⟩ := h.near; ⟨x, hx, hx'.trans hle⟩⟩

lemma of_exact (hd : ‖d‖ ≤ A) (he : QZ.mk d = u) : IsLift A 0 u d :=
  ⟨hd, fun _ => he, zero_smul .., ⟨d, he, by simpa using (norm_nonneg _).trans hd⟩⟩

lemma zero : IsLift 0 q 0 0 :=
  ⟨by simp, fun _ => map_zero _, by simp, 0, map_zero _, by simp⟩

lemma add (h : IsLift A q u d) (k : IsLift B q v e) :
    IsLift (A+B) q (u+v) (d+e) := by
  constructor
  · exact (norm_add_le _ _).trans (add_le_add h.bound k.bound)
  · intro hq; rw [map_add, h.exact' hq, k.exact' hq]
  · rw [map_add, smul_add, h.grid, k.grid, add_zero]
  · obtain ⟨x, hx, hx'⟩ := h.near
    obtain ⟨y, hy, hy'⟩ := k.near
    refine ⟨x+y, by rw [map_add, hx, hy], le_trans ?_ (add_le_add hx' hy')⟩
    rw [show d+e-(x+y) = (d-x)+(e-y) by abel, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)

lemma neg (h : IsLift A q u d) : IsLift A q (-u) (-d) := by
  constructor
  · simpa using h.bound
  · intro hq; rw [map_neg, h.exact' hq]
  · rw [map_neg, smul_neg, h.grid, neg_zero]
  · obtain ⟨x, hx, hx'⟩ := h.near
    refine ⟨-x, by rw [map_neg, hx], ?_⟩
    rwa [show -d - -x = -(d-x) by abel, norm_neg]

lemma sub (h : IsLift A q u d) (k : IsLift B q v e) :
    IsLift (A+B) q (u-v) (d-e) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma zsmul (h : IsLift A q u d) (z : ℤ) :
    IsLift (‖z‖ * A) q (z • u) (z • d) := by
  constructor
  · exact (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left h.bound (norm_nonneg _))
  · intro hq; rw [map_zsmul, h.exact' hq]
  · rw [map_zsmul, smul_comm, h.grid, smul_zero]
  · obtain ⟨x, hx, hx'⟩ := h.near
    refine ⟨z • x, by rw [map_zsmul, hx], ?_⟩
    rw [← smul_sub]
    refine (mul_le_mul_of_nonneg_left (norm_zsmul_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hx' (norm_nonneg _)

lemma sum {ι : Type*} {A : ι → ℝ} {u : ι → QZ} {d : ι → ℚ} {s : Finset ι}
    (h : ∀ i ∈ s, IsLift (A i) q (u i) (d i)) :
    IsLift (∑ i ∈ s, A i) q (∑ i ∈ s, u i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end IsLift

/-- Canonical choice used at a station, in [0,1). -/
def pick (q : ℕ) (u : QZ) : ℚ :=
  if q = 0 then u.rep else (⌊(q:ℚ) * u.rep⌋ : ℚ) / q

@[simp] lemma pick_zero_left (u : QZ) : pick 0 u = u.rep := ite_eq_left rfl

@[simp] lemma pick_zero_right (q : ℕ) : pick q 0 = 0 := by simp [pick]

lemma mul_pick (q : ℕ) (u : QZ) :
    (q : ℚ) * pick q u = ⌊(q:ℚ) * u.rep⌋ := by
  by_cases h : q = 0
  · simp [h]
  · rw [pick, ite_eq_right h, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)]

lemma pick_nonneg (q : ℕ) (u : QZ) : 0 ≤ pick q u := by
  have := u.rep_nonneg
  rw [pick]
  split
  · exact this
  refine div_nonneg ?_ (by positivity)
  exact_mod_cast Int.floor_nonneg.mpr (show 0 ≤ (q:ℚ) * u.rep by positivity)

lemma pick_le_rep (q : ℕ) (u : QZ) : pick q u ≤ u.rep := by
  rcases Nat.eq_zero_or_pos q with rfl | h
  · simp
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos (α:=ℚ) |>.mpr h)
  rw [mul_pick]
  exact Int.floor_le _

lemma pick_lt_one (q : ℕ) (u : QZ) : pick q u < 1 :=
  (pick_le_rep q u).trans_lt u.rep_lt_one

lemma norm_pick_lt_one (q : ℕ) (u : QZ) : ‖pick q u‖ < 1 := by
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg (Rat.cast_nonneg.mpr (pick_nonneg q u))]
  exact_mod_cast pick_lt_one q u

lemma pick_error (q : ℕ) (u : QZ) : (q:ℝ) * ‖pick q u - u.rep‖ < 1 := by
  have h : (q:ℚ) * |u.rep - pick q u| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (pick_le_rep q u)), mul_sub, mul_pick]
    exact Int.fract_lt_one _
  rw [norm_sub_rev, ← Rat.norm_cast_real, Real.norm_eq_abs]
  exact_mod_cast h

lemma isLift_pick (q : ℕ) (u : QZ) : IsLift 1 q u (pick q u) where
  bound := (norm_pick_lt_one q u).le
  exact' h := by rw [h, pick_zero_left, QZ.mk_rep]
  grid := by rw [← map_nsmul, nsmul_eq_mul, mul_pick, QZ.mk_intCast]
  near := ⟨u.rep, u.mk_rep, (pick_error q u).le⟩

lemma IsLift.params {A : ℝ} {q : ℕ} {d : ℚ} (h : IsLift A q 0 d) :
    ∃ z w : ℤ, ‖z‖ ≤ 2 * A ∧ ‖w‖ ≤ A ∧ d = z + (w : ℚ) / q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨z, rfl⟩ := (QZ.mk_eq_zero d).mp (h.exact' rfl)
    have hd : ‖z‖ ≤ A := by simpa using h.bound
    exact ⟨z, 0, hd.trans (by linarith [h.nonneg]), by simpa using h.nonneg, by simp⟩
  obtain ⟨x, hx, hx'⟩ := h.near
  obtain ⟨z, rfl⟩ := (QZ.mk_eq_zero _).mp hx
  have hw : QZ.mk ((q:ℚ) * (d-z)) = 0 := by
    rw [← nsmul_eq_mul, map_nsmul, map_sub, hx, sub_zero, h.grid]
  obtain ⟨w, hw⟩ := (QZ.mk_eq_zero _).mp hw
  refine ⟨z, w, ?_, ?_, ?_⟩
  · have hnear : ‖d - (z : ℚ)‖ ≤ A :=
      (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hq)).trans hx'
    rw [two_mul]
    simpa using (norm_sub_le d (d-z)).trans (add_le_add h.bound hnear)
  · rw [← Int.norm_cast_rat, hw, norm_mul]
    rwa [← Rat.norm_cast_real (q:ℚ), Rat.cast_natCast, Real.norm_natCast]
  · rw [hw, mul_div_cancel_left₀ _ (by positivity)]
    abel

open scoped Classical

def palette (A q : ℕ) : Finset ℚ :=
  let S := Finset.Icc (-(2 * A : ℤ)) (2 * A)
  ((S ×ˢ S).image fun zw => zw.1 + (zw.2 : ℚ) / q).filter (IsLift A q 0)

@[simp] lemma mem_palette {A q : ℕ} {d : ℚ} :
    d ∈ palette A q ↔ IsLift A q 0 d := by
  rw [palette, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨z, w, hz, hw, hd⟩ := h.params
  replace hw := hw.trans (show (A:ℝ) ≤ 2 * A by linarith)
  rw [← Int.norm_cast_real, Real.norm_eq_abs, abs_le] at hz hw
  refine Finset.mem_image.mpr ⟨(z,w), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, hd.symm⟩
  · exact_mod_cast hz
  · exact_mod_cast hw

lemma card_palette (A q : ℕ) : (palette A q).card ≤ (4*A+1)^2 := by
  unfold palette
  refine (Finset.card_filter_le ..).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Int.card_Icc, ← sq]
  exact Nat.pow_le_pow_left (by omega) _

end MumfordTate.L
end OAI.NumberTheory.Transcendence
