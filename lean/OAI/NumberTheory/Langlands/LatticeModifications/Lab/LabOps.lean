module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabWide

/-!
# Label cone order and boundedness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open Set Filter Topology

variable {ι : Type} {L : Lab ι} {x y z u v : ι → ℝ} {a b : ℝ}

theorem Pos.add (h : L.Pos x) (g : L.Pos y) : L.Pos (x + y) := L.add h g

theorem Pos.smul (h : L.Pos x) (ha : 0 < a) : L.Pos (a • x) := L.smul ha h

theorem Pos.mem (h : L.Pos x) : {w | L.Pos w} ∈ 𝓝 x := L.isOpen.mem_nhds h

theorem Pos.nn (h : L.Pos x) : L.NN x := subset_closure h

theorem closed_nn (L : Lab ι) : IsClosed {w | L.NN w} := isClosed_closure

theorem nn_zero (L : Lab ι) : L.NN 0 := by
  have t : Tendsto (fun r : ℝ => r • L.unit) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi 0) (tendsto_id.smul_const L.unit : Tendsto _ (𝓝 (0 : ℝ)) _))
  exact mem_closure_of_tendsto t (eventually_mem_nhdsWithin.mono fun _ => L.unit_pos.smul)

theorem Pos.add_nn (hx : L.Pos x) (hy : L.NN y) : L.Pos (x + y) := by
  have t : Tendsto (fun w => x + y - w) (𝓝 y) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x+y)).sub (tendsto_id (x := 𝓝 y))
  obtain ⟨w, bw, pw⟩ := mem_closure_iff_nhds.mp hy _ (t hx.mem)
  simpa using L.add (show L.Pos (x + y - w) from bw) pw

theorem NN.add_pos (hx : L.NN x) (hy : L.Pos y) : L.Pos (x + y) := by
  rw [add_comm]; exact hy.add_nn hx

theorem NN.add (hx : L.NN x) (hy : L.NN y) : L.NN (x + y) := by
  have m : MapsTo (x + ·) {w | L.Pos w} {w | L.Pos w} := fun _ => hx.add_pos
  exact m.closure (by fun_prop) hy

theorem NN.smul (hx : L.NN x) (ha : 0 ≤ a) : L.NN (a • x) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using L.nn_zero
  · have m : MapsTo (a • ·) {w | L.Pos w} {w | L.Pos w} := fun _ => L.smul ha
    exact m.closure (by fun_prop) hx

theorem NN.of_smul (hx : L.NN (a • x)) (ha : 0 < a) : L.NN x := by
  simpa [ha.ne'] using hx.smul (inv_pos.mpr ha).le

variable {J : Type*} {f : J → ι → ℝ}

theorem NN.sum (s : Finset J) (h : ∀ j ∈ s, L.NN (f j)) : L.NN (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using L.nn_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem Pos.sum (s : Finset J) (h : ∀ j ∈ s, L.NN (f j))
    (hex : ∃ j ∈ s, L.Pos (f j)) : L.Pos (∑ j ∈ s, f j) := by
  classical
  obtain ⟨j, hj, hjp⟩ := hex
  rw [← Finset.add_sum_erase _ _ hj]
  exact hjp.add_nn (NN.sum _ fun _ ha => h _ (Finset.mem_of_mem_erase ha))

theorem le_iff : L.Le x y ↔ L.NN (y - x) := .rfl

theorem Le.nn_sub (h : L.Le x y) : L.NN (y - x) := h

theorem leSelf (L : Lab ι) (x) : L.Le x x := by rw [le_iff, sub_self]; exact L.nn_zero

theorem Le.trans (h : L.Le x y) (g : L.Le y z) : L.Le x z := by
  rw [le_iff]; simpa using g.nn_sub.add h.nn_sub

theorem Le.neg (h : L.Le x y) : L.Le (-y) (-x) := by
  rw [le_iff, neg_sub_neg]; exact h

theorem Le.add (h : L.Le x y) (g : L.Le u v) : L.Le (x + u) (y + v) := by
  rw [le_iff, add_sub_add_comm]; exact h.nn_sub.add g.nn_sub

theorem Le.sub (h : L.Le x y) (g : L.Le u v) : L.Le (x - v) (y - u) := by
  simpa [sub_eq_add_neg] using h.add g.neg

theorem Le.smul (h : L.Le x y) (ha : 0 ≤ a) : L.Le (a • x) (a • y) := by
  rw [le_iff, ← smul_sub]; exact h.nn_sub.smul ha

theorem Le.of_smul (h : L.Le (a • x) (a • y)) (ha : 0 < a) : L.Le x y := by
  simpa [ha.ne'] using h.smul (inv_pos.mpr ha).le

theorem zero_le_iff : L.Le 0 x ↔ L.NN x := by rw [le_iff, sub_zero]

theorem NN.le (h : L.NN x) : L.Le 0 x := zero_le_iff.mpr h

theorem NN.mono (h : L.NN x) (g : L.Le x y) : L.NN y := zero_le_iff.mp (h.le.trans g)

theorem Pos.mono (h : L.Pos x) (g : L.Le x y) : L.Pos y := by simpa using g.nn_sub.add_pos h

theorem NN.le_smul (h : L.NN x) (hab : a ≤ b) : L.Le (a • x) (b • x) := by
  rw [le_iff, ← sub_smul]; exact h.smul (sub_nonneg.mpr hab)

theorem Le.sum (s : Finset J) {g : J → ι → ℝ} (h : ∀ j ∈ s, L.Le (f j) (g j)) :
    L.Le (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  rw [le_iff, ← Finset.sum_sub_distrib]; exact NN.sum s h

theorem Fits.le (h : L.Fits x y) : L.Le x y := h.1

theorem Fits.neg_le (h : L.Fits x y) : L.Le (-x) y := h.2

theorem Fits.nn (h : L.Fits x y) : L.NN y := by
  refine NN.of_smul (a := 2) ?_ (by norm_num)
  rw [two_smul, ← zero_le_iff]; simpa using h.le.add h.neg_le

theorem Fits.mono (h : L.Fits x y) (g : L.Le y z) : L.Fits x z :=
  ⟨h.le.trans g, h.neg_le.trans g⟩

theorem Fits.neg (h : L.Fits x y) : L.Fits (-x) y := ⟨h.neg_le, by rw [neg_neg]; exact h.le⟩

theorem Fits.add (h : L.Fits x y) (g : L.Fits u v) : L.Fits (x + u) (y + v) :=
  ⟨h.le.add g.le, by rw [neg_add]; exact h.neg_le.add g.neg_le⟩

theorem Fits.sub (h : L.Fits x y) (g : L.Fits u v) : L.Fits (x - u) (y + v) := by
  simpa [sub_eq_add_neg] using h.add g.neg

theorem Fits.smul (h : L.Fits x y) (ha : 0 ≤ a) : L.Fits (a • x) (a • y) :=
  ⟨h.le.smul ha, by rw [← smul_neg]; exact h.neg_le.smul ha⟩

theorem Fits.smul_abs (h : L.Fits x y) (ha : |a| ≤ b) : L.Fits (a • x) (b • y) := by
  refine Fits.mono ?_ (h.nn.le_smul ha)
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]; exact h.smul ha
  · simpa [abs_of_nonpos ha] using (h.smul (abs_nonneg a)).neg

theorem NN.fits_zero (h : L.NN y) : L.Fits 0 y := ⟨h.le, by simpa using h.le⟩

theorem NN.fits (h : L.NN x) : L.Fits x x :=
  ⟨L.leSelf _, by rw [le_iff, sub_neg_eq_add]; exact h.add h⟩

theorem Fits.sum (s : Finset J) {g : J → ι → ℝ} (h : ∀ j ∈ s, L.Fits (f j) (g j)) :
    L.Fits (∑ j ∈ s, f j) (∑ j ∈ s, g j) :=
  ⟨Le.sum s fun _ hj => (h _ hj).le, by
    rw [← Finset.sum_neg_distrib]; exact Le.sum s fun _ hj => (h _ hj).neg_le⟩

variable {p q : ι → ℂ}

theorem rc_add_ic (p : ι → ℂ) : rc (re p) + ic (im p) = p := by
  ext i
  simp [ic, mul_comm Complex.I]

theorem re_smul (c : ℂ) (p : ι → ℂ) :
    re (c • p) = c.re • re p - c.im • im p := by ext; simp

theorem im_smul (c : ℂ) (p : ι → ℂ) :
    im (c • p) = c.re • im p + c.im • re p := by ext; simp

theorem FitsC.real (h : L.FitsC p y) : L.Fits (re p) y := h.1

theorem FitsC.imag (h : L.FitsC p y) : L.Fits (im p) y := h.2

theorem FitsC.nn (h : L.FitsC p y) : L.NN y := h.real.nn

theorem FitsC.mono (h : L.FitsC p y) (g : L.Le y z) : L.FitsC p z :=
  ⟨h.real.mono g, h.imag.mono g⟩

theorem FitsC.neg (h : L.FitsC p y) : L.FitsC (-p) y := by
  simp only [FitsC, map_neg]; exact ⟨h.real.neg, h.imag.neg⟩

theorem FitsC.add (h : L.FitsC p y) (g : L.FitsC q v) : L.FitsC (p + q) (y + v) := by
  simp only [FitsC, map_add]; exact ⟨h.real.add g.real, h.imag.add g.imag⟩

theorem FitsC.sub (h : L.FitsC p y) (g : L.FitsC q v) : L.FitsC (p - q) (y + v) := by
  simpa [sub_eq_add_neg] using h.add g.neg

theorem FitsC.smul (h : L.FitsC p y) (ha : 0 ≤ a) : L.FitsC (a • p) (a • y) := by
  simp only [FitsC, map_smul]; exact ⟨h.real.smul ha, h.imag.smul ha⟩

theorem FitsC.smul_abs (h : L.FitsC p y) (ha : |a| ≤ b) : L.FitsC (a • p) (b • y) := by
  simp only [FitsC, map_smul]; exact ⟨h.real.smul_abs ha, h.imag.smul_abs ha⟩

theorem FitsC.csmul (h : L.FitsC p y) {c : ℂ} (hc : ‖c‖ ≤ b) :
    L.FitsC (c • p) ((2 * b) • y) := by
  have hr := (Complex.abs_re_le_norm c).trans hc
  have hi := (Complex.abs_im_le_norm c).trans hc
  rw [FitsC, two_mul, add_smul, re_smul, im_smul]
  exact ⟨(h.real.smul_abs hr).sub (h.imag.smul_abs hi),
    (h.imag.smul_abs hr).add (h.real.smul_abs hi)⟩

theorem NN.fitsC_zero (h : L.NN y) : L.FitsC 0 y := by
  simp only [FitsC, map_zero]; exact ⟨h.fits_zero, h.fits_zero⟩

theorem Fits.to_rc (h : L.Fits x y) : L.FitsC (rc x) y := by
  rw [FitsC, re_rc, im_rc]; exact ⟨h, h.nn.fits_zero⟩

theorem Fits.to_ic (h : L.Fits x y) : L.FitsC (ic x) y := by
  rw [FitsC, re_ic, im_ic]; exact ⟨h.nn.fits_zero, h⟩

theorem Fits.rc_smul (h : L.Fits x y) {c : ℂ} (hc : ‖c‖ ≤ b) :
    L.FitsC (c • rc x) (b • y) := by
  simp only [FitsC, re_smul, im_smul, re_rc, im_rc, smul_zero, sub_zero, zero_add]
  exact ⟨h.smul_abs ((Complex.abs_re_le_norm c).trans hc),
    h.smul_abs ((Complex.abs_im_le_norm c).trans hc)⟩

theorem FitsC.sum (s : Finset J) {g : J → ι → ℂ} (h : ∀ j ∈ s, L.FitsC (g j) (f j)) :
    L.FitsC (∑ j ∈ s, g j) (∑ j ∈ s, f j) := by
  rw [FitsC, map_sum, map_sum]
  exact ⟨Fits.sum s fun _ hj => (h _ hj).real, Fits.sum s fun _ hj => (h _ hj).imag⟩

theorem mem_tube : p ∈ L.tube ↔ L.Pos (im p) := .rfl

theorem mem_ctube : p ∈ L.ctube ↔ L.NN (im p) := .rfl

theorem tube_subset_ctube (L : Lab ι) : L.tube ⊆ L.ctube := fun _ hp => Pos.nn hp

theorem zero_mem_ctube (L : Lab ι) : 0 ∈ L.ctube := by
  rw [mem_ctube, map_zero]; exact L.nn_zero

theorem add_mem_ctube (hp : p ∈ L.ctube) (hq : q ∈ L.ctube) : p + q ∈ L.ctube := by
  rw [mem_ctube, map_add]; exact NN.add hp hq

theorem add_mem_tube (hp : p ∈ L.tube) (hq : q ∈ L.ctube) : p + q ∈ L.tube := by
  rw [mem_tube, map_add]; exact Pos.add_nn hp hq

theorem FitsC.ctube (h : L.FitsC q (im p)) : p + q ∈ L.ctube := by
  rw [mem_ctube, map_add]; simpa using h.imag.neg_le.nn_sub

theorem FitsC.tube (h : L.FitsC q (a • im p)) (hp : p ∈ L.tube) (ha : a < 1) :
    p + q ∈ L.tube := by
  have hj := Pos.smul hp (sub_pos.mpr ha)
  have hsum := hj.add_nn h.imag.neg_le.nn_sub
  rwa [sub_neg_eq_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, ← map_add] at hsum

@[fun_prop] theorem continuous_qr : Continuous (qr (ι := ι)) := by
  apply continuous_pi
  intro i
  simp only [qr_apply]; fun_prop

@[fun_prop] theorem continuous_rc : Continuous (rc (ι := ι)) := by
  apply continuous_pi
  intro i
  simp only [rc_apply]; fun_prop

@[fun_prop] theorem continuous_re : Continuous (re (ι := ι)) := by
  apply continuous_pi
  intro i
  simp only [re_apply]; fun_prop

@[fun_prop] theorem continuous_im : Continuous (im (ι := ι)) := by
  apply continuous_pi
  intro i
  simp only [im_apply]; fun_prop

@[fun_prop] theorem continuous_ic : Continuous (ic (ι := ι)) :=
  continuous_rc.const_smul _

theorem open_tube (L : Lab ι) : IsOpen L.tube := L.isOpen.preimage continuous_im

theorem closed_ctube (L : Lab ι) : IsClosed L.ctube := L.closed_nn.preimage continuous_im

theorem tendsto_lift (hp : p ∈ L.ctube) (hq : q ∈ L.tube) :
    Tendsto (fun t : ℝ => p + t • q) (𝓝[>] 0) (𝓝[L.tube] p) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun t : ℝ => p + t • q) by fun_prop).tendsto 0
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [mem_tube, map_add, map_smul]
    exact NN.add_pos hp (L.smul ht hq)

theorem neBot_tube (hp : p ∈ L.ctube) : (𝓝[L.tube] p).NeBot :=
  (tendsto_lift hp L.base_mem).neBot

theorem closure_tube (L : Lab ι) : closure L.tube = L.ctube :=
  Subset.antisymm (closure_minimal L.tube_subset_ctube L.closed_ctube)
    fun _ hp => mem_closure_iff_nhdsWithin_neBot.mpr (neBot_tube hp)

theorem dense_qr : DenseRange (qr (ι := ι)) :=
  DenseRange.piMap (fun _ => Rat.denseRange_cast)

theorem exists_qpos (L : Lab ι) : ∃ q, L.Pos (qr q) :=
  dense_qr.exists_mem_open L.isOpen L.exists_pos

theorem NN.closure_qpos (h : L.NN x) :
    x ∈ closure ({y | L.Pos y} ∩ range qr) := by
  refine closure_minimal ?_ isClosed_closure h
  intro y hy
  rw [mem_closure_iff]
  intro s hs hys
  obtain ⟨q, hqs, hq⟩ := dense_qr.exists_mem_open (hs.inter L.isOpen) ⟨_, hys, hy⟩
  exact ⟨_, hqs, hq, q, rfl⟩

theorem Pos.eventually_fits (h : L.Pos x) : ∀ᶠ y in 𝓝 0, L.Fits y x := by
  have e : ∀ᶠ y in 𝓝 0, L.Pos (x - y) := by
    have : Tendsto (x - ·) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (x - ·) by fun_prop).tendsto 0
    exact this h.mem
  have tn : Tendsto (fun w : ι → ℝ => -w) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ι → ℝ)
  filter_upwards [e, tn.eventually e] with y h₁ h₂
  exact ⟨h₁.nn, h₂.nn⟩

theorem Pos.eventually_fitsC (h : L.Pos x) : ∀ᶠ p in 𝓝 0, L.FitsC p x := by
  have tr : Tendsto (re (ι := ι)) (𝓝 0) (𝓝 0) := by simpa using (continuous_re (ι := ι)).tendsto 0
  have ti : Tendsto (im (ι := ι)) (𝓝 0) (𝓝 0) := by simpa using (continuous_im (ι := ι)).tendsto 0
  exact (tr.eventually h.eventually_fits).and (ti.eventually h.eventually_fits)

theorem eventually_pos_compact {A B : Set (ι → ℝ)} (ca : IsCompact A) (cb : IsCompact B)
    (hb : ∀ y ∈ B, L.Pos y) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ A, ∀ y ∈ B, L.Pos (y - t • x) := by
  have cont : Continuous (fun p : ℝ × ((ι → ℝ) × (ι → ℝ)) => p.2.2 - p.1 • p.2.1) := by fun_prop
  obtain ⟨u, v, uo, _, zu, bv, hw⟩ := generalized_tube_lemma
    (isCompact_singleton (x := 0)) (ca.prod cb) (L.isOpen.preimage cont) (by
      rintro ⟨_, x, y⟩ ⟨rfl, hx, hy⟩; simpa using hb y hy)
  filter_upwards [uo.mem_nhds (zu (mem_singleton _))] with t ht x hx y hy
  exact @hw (t, x, y) ⟨ht, bv ⟨hx, hy⟩⟩

theorem compact_fits {A B : Set (ι → ℝ)} (ca : IsCompact A) (cb : IsCompact B)
    (hb : ∀ y ∈ B, L.Pos y) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ A, ∀ y ∈ B, L.Fits x (k • y) := by
  have e := (eventually_pos_compact ca cb hb).and
    (eventually_pos_compact (ca.image continuous_neg) cb hb)
  obtain ⟨t, ⟨ht, ht'⟩, tp⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  have tp : 0 < t := tp
  refine ⟨t⁻¹, inv_pos.mpr tp, fun x hx y hy => ?_⟩
  constructor
  · refine Le.of_smul ?_ tp
    rw [smul_inv_smul₀ tp.ne']
    exact (ht x hx y hy).nn
  · refine Le.of_smul ?_ tp
    rw [smul_inv_smul₀ tp.ne']
    exact (ht' _ ⟨x, hx, rfl⟩ y hy).nn

theorem compact_fitsC {A : Set (ι → ℂ)} {B : Set (ι → ℝ)} (ca : IsCompact A)
    (cb : IsCompact B) (hb : ∀ y ∈ B, L.Pos y) :
    ∃ k : ℝ, 0 < k ∧ ∀ p ∈ A, ∀ y ∈ B, L.FitsC p (k • y) := by
  obtain ⟨k, hk, h⟩ := compact_fits
    ((ca.image continuous_re).union (ca.image continuous_im)) cb hb
  exact ⟨k, hk, fun p hp y hy => ⟨h _ (Or.inl ⟨p, hp, rfl⟩) y hy,
    h _ (Or.inr ⟨p, hp, rfl⟩) y hy⟩⟩

theorem Pos.exists_fits (h : L.Pos y) (x : ι → ℝ) :
    ∃ k : ℝ, 0 < k ∧ L.Fits x (k • y) := by
  simpa using compact_fits (L := L) (isCompact_singleton (x := x))
    (isCompact_singleton (x := y)) (by simpa)

theorem Pos.exists_fitsC (h : L.Pos y) (p : ι → ℂ) :
    ∃ k : ℝ, 0 < k ∧ L.FitsC p (k • y) := by
  simpa using compact_fitsC (L := L) (isCompact_singleton (x := p))
    (isCompact_singleton (x := y)) (by simpa)

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
