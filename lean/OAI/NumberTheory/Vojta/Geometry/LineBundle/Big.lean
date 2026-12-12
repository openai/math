module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension

/-!
# Big line bundles: basic API

High powers twisted by any fixed bundle have a section with nonempty affine unit locus
contained in any prescribed nonempty open (on an irreducible qcqs scheme).
-/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

lemma Eff.qEff (h : Eff L) : QEff L := ⟨1, Nat.one_pos, by simpa⟩

lemma Big.qEff (h : Big L) : QEff L :=
  let ⟨d, hd, s, hs, hx, _⟩ := h
  ⟨d, hd, s, hs, hx⟩

lemma Eff.of_isomorphic (h : Eff L) (e : L.Isomorphic M) : Eff M := by
  obtain ⟨s, hs, x, hx⟩ := h
  obtain ⟨u, rfl⟩ := isomorphic_iff.mp e
  exact ⟨u.val * s, reg_principalLine_mul.mpr hs, x, (Pi.isUnit_iff.mp u.isUnit x).mul hx⟩

lemma QEff.of_isomorphic (h : QEff L) (e : L.Isomorphic M) : QEff M :=
  let ⟨d, hd, h⟩ := h
  ⟨d, hd, h.of_isomorphic (e.pow d)⟩

lemma Big.of_isomorphic (h : Big L) (e : L.Isomorphic M) : Big M := by
  obtain ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩ := h
  obtain ⟨u, hu⟩ := isomorphic_iff.mp (e.pow d)
  refine ⟨d, hd, ?_⟩
  rw [← hu]
  exact ⟨u.val * s, reg_principalLine_mul.mpr hs,
    ⟨x, (Pi.isUnit_iff.mp u.isUnit x).mul hx⟩, by simpa⟩

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.eff_iff (e : L.Isomorphic M) :
    Eff L ↔ Eff M :=
  ⟨(·.of_isomorphic e), (·.of_isomorphic e.symm)⟩

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.qEff_iff (e : L.Isomorphic M) :
    QEff L ↔ QEff M :=
  ⟨(·.of_isomorphic e), (·.of_isomorphic e.symm)⟩

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.big_iff (e : L.Isomorphic M) :
    Big L ↔ Big M :=
  ⟨(·.of_isomorphic e), (·.of_isomorphic e.symm)⟩


lemma Eff.pow (h : Eff L) (n : ℕ) : Eff (L ^ n) :=
  let ⟨s, hs, x, hx⟩ := h
  ⟨s^n, hs.pow n, x, hx.pow n⟩

lemma QEff.pow (h : QEff L) (n : ℕ) : QEff (L ^ n) := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [pow_right_comm]
  exact h.pow n

lemma QEff.of_pow {n : ℕ} (h : QEff (L ^ n)) (hn : 0 < n) : QEff L :=
  let ⟨d, hd, h⟩ := h
  ⟨n*d, Nat.mul_pos hn hd, by rwa [pow_mul]⟩

lemma qEff_pow_iff {n : ℕ} (hn : 0 < n) : QEff (L ^ n) ↔ QEff L :=
  ⟨(·.of_pow hn), (·.pow n)⟩

lemma Big.pow (h : Big L) {n : ℕ} (hn : 0 < n) : Big (L ^ n) := by
  obtain ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [pow_right_comm]
  exact ⟨s^n, hs.pow n, ⟨x, hx.pow n⟩, by rwa [X.unitOpen_pow _ hn.ne']⟩

lemma Big.of_pow {n : ℕ} (h : Big (L ^ n)) (hn : 0 < n) : Big L :=
  let ⟨d, hd, h⟩ := h
  ⟨n*d, Nat.mul_pos hn hd, by rwa [pow_mul]⟩

lemma big_pow_iff {n : ℕ} (hn : 0 < n) : Big (L ^ n) ↔ Big L :=
  ⟨(·.of_pow hn), (·.pow hn)⟩

lemma Eff.pull (h : Eff L) (f : Y ⟶ X) [IsDominant f] : Eff (f.lineMap L) := by
  obtain ⟨s, hs, x, hx⟩ := h
  obtain ⟨y, hy⟩ := f.denseRange.exists_mem_open (X.unitOpen s).isOpen
    ⟨x, hs.mem_unitOpen.mpr hx⟩
  exact ⟨_, hs.pull f, y, (hs.mem_unitOpen.mp hy).map (f.mapOs y)⟩

lemma QEff.pull (h : QEff L) (f : Y ⟶ X) [IsDominant f] : QEff (f.lineMap L) :=
  let ⟨d, hd, h⟩ := h
  ⟨d, hd, by rw [← map_pow]; exact h.pull f⟩

lemma Big.pull_affine (h : Big L) (f : Y ⟶ X) [IsDominant f] [IsAffineHom f] :
    Big (f.lineMap L) := by
  obtain ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩ := h
  obtain ⟨y, hy⟩ := f.denseRange.exists_mem_open (X.unitOpen s).isOpen
    ⟨x, hs.mem_unitOpen.mpr hx⟩
  refine ⟨d, hd, ?_⟩
  rw [← map_pow]
  exact ⟨_, hs.pull f, ⟨y, (hs.mem_unitOpen.mp hy).map (f.mapOs y)⟩,
    by rw [← hs.preimage_unitOpen]; exact ha.preimage f⟩

lemma big_of_section {s : X.Raw} (hs : L.Reg s) (hx : ∃ x, IsUnit (s x))
    (ha : IsAffineOpen (X.unitOpen s)) : Big L :=
  ⟨1, Nat.one_pos, s, by rw [pow_one]; exact hs, hx, ha⟩

section

variable [Nonempty X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.GloballyGenerated.eff (h : L.GloballyGenerated) :
    Eff L := let x := Classical.ofNonempty; let ⟨s, hs, hx⟩ := h x; ⟨s, hs, x, hx⟩

lemma eff_one : Eff (1 : X.Line) := globallyGenerated_one.eff

lemma qEff_one : QEff (1 : X.Line) := eff_one.qEff

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.IsAmple.big (h : L.IsAmple) : Big L :=
  let x := Classical.ofNonempty
  let ⟨d, hd, s, hs, hx, ha⟩ := h.exists_affine x
  ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩

lemma big_of_subsingleton [Subsingleton X] (L : X.Line) : Big L := by
  let x : X := Classical.ofNonempty
  obtain ⟨u, hu⟩ := L.exists_frame' x
  refine big_of_section (s := u.val) (fun y => (Subsingleton.elim x y) ▸ hu)
    ⟨x, Pi.isUnit_iff.mp u.isUnit x⟩ ?_
  rw [Scheme.unitOpen_coe_unit]
  exact isAffineOpen_top X

end

variable [IrreducibleSpace X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.isUnit_gen {s : X.Raw}
    (hs : L.Reg s) (hx : ∃ x, IsUnit (s x)) : IsUnit (s (genericPoint X)) := by
  obtain ⟨x, hx⟩ := hx
  exact hs.mem_unitOpen.mp (((genericPoint_spec X).mem_open_set_iff (X.unitOpen s).isOpen).mpr
    ⟨x, trivial, hs.mem_unitOpen.mpr hx⟩)

lemma Eff.exists_section (h : Eff L) : ∃ s : X.Raw, L.Reg s ∧ IsUnit (s (genericPoint X)) :=
  let ⟨s, hs, hx⟩ := h
  ⟨s, hs, hs.isUnit_gen hx⟩

lemma Eff.mul (h : Eff L) (h' : Eff M) : Eff (L*M) :=
  let ⟨_, hs, hx⟩ := h.exists_section
  let ⟨_, ht, hy⟩ := h'.exists_section
  ⟨_, hs.mul ht, genericPoint X, hx.mul hy⟩

lemma QEff.mul (h : QEff L) (h' : QEff M) : QEff (L*M) := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨n, hn, h'⟩ := h'
  refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, Nat.mul_comm, pow_mul]
  exact (h.pow _).mul (h'.pow _)


lemma Big.mul_eff (h : Big L) (h' : Eff M) : Big (L*M) := by
  obtain ⟨d, hd, s, hs, hx, ha⟩ := h
  obtain ⟨t, ht, hy⟩ := (h'.pow d).exists_section
  exact ⟨d, hd, s*t, by rw [mul_pow]; exact hs.mul ht, ⟨_, (hs.isUnit_gen hx).mul hy⟩,
    by rw [Scheme.unitOpen_mul]; exact ht.isAffineOpen_inf ha⟩

lemma Big.mul_qEff (h : Big L) (h' : QEff M) : Big (L*M) := by
  obtain ⟨d, hd, h'⟩ := h'
  apply (big_pow_iff hd).mp
  rw [mul_pow]
  exact (h.pow hd).mul_eff h'

lemma Big.mul (h : Big L) (h' : Big M) : Big (L*M) := h.mul_qEff h'.qEff

variable [CompactSpace X] [QuasiSeparatedSpace X]

-- Next two proofs adapted from Transcendence.Geo.Proj.AmplePowers.
-- As for IsAmple.exists_unitOpen_le, at the generic point.
lemma Big.exists_unitOpen_le (h : Big L) {U : X.Opens} (hU : genericPoint X ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ genericPoint X ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨_, hU⟩ : U)
    (ht.mem_unitOpen.mpr (ht.isUnit_gen hu))
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

lemma Big.exists_eventually_unitOpen (h : Big L) (M : X.Line)
    {U : X.Opens} (hx : genericPoint X ∈ U) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  let x := genericPoint X
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx, hxW⟩, hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

lemma Big.eventually_eff_big (h : Big L) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, Eff (L^n * M) ∧ Big (L^n * M) := by
  obtain ⟨V, hx, ha, -, h⟩ := h.exists_eventually_unitOpen M (U := ⊤) trivial
  filter_upwards [h] with n hn
  obtain ⟨s, hs, rfl⟩ := hn
  exact ⟨⟨s, hs, _, hs.mem_unitOpen.mp hx⟩, big_of_section hs ⟨_, hs.mem_unitOpen.mp hx⟩ ha⟩

lemma Big.eventually_eff_div (h : Big L) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, Eff (L^n / M) := by
  filter_upwards [h.eventually_eff_big M⁻¹] with n hn
  rw [div_eq_mul_inv]
  exact hn.1

lemma Big.exists_eff_div (h : Big L) (M : X.Line) :
    ∃ n : ℕ, 0 < n ∧ Eff (L^n / M) :=
  ((eventually_gt_atTop 0).and (h.eventually_eff_div M)).exists

lemma big_iff_exists_eff_div (hM : Big M) :
    Big L ↔ ∃ n : ℕ, 0 < n ∧ Eff (L^n / M) := by
  refine ⟨(·.exists_eff_div _), ?_⟩
  rintro ⟨n, hn, he⟩
  exact (big_pow_iff hn).mp (by simpa using hM.mul_eff he)

lemma big_iff_exists_qEff_div (hM : Big M) :
    Big L ↔ ∃ n : ℕ, 0 < n ∧ QEff (L^n / M) := by
  constructor
  · intro h
    obtain ⟨n, hn, he⟩ := h.exists_eff_div M
    exact ⟨n, hn, he.qEff⟩
  · rintro ⟨n, hn, he⟩
    exact (big_pow_iff hn).mp (by simpa using hM.mul_qEff he)


lemma Big.pull_small (h : Big L) (f : Y ⟶ X) [IsDominant f] {U : X.Opens} {V : Y.Opens}
    (hU : genericPoint X ∈ U) (ha : IsAffineOpen V) (hle : f ⁻¹ᵁ U ≤ V) :
    Big (f.lineMap L) := by
  obtain ⟨d, hd, s, hs, hx, -, hi⟩ := h.exists_unitOpen_le hU
  obtain ⟨y, hy⟩ := f.denseRange.exists_mem_open (X.unitOpen s).isOpen ⟨_, hx⟩
  refine ⟨d, hd, ?_⟩
  rw [← map_pow]
  refine ⟨_, hs.pull f, ⟨y, (hs.mem_unitOpen.mp hy).map (f.mapOs y)⟩, ?_⟩
  have le : Y.unitOpen (f.rawMap s) ≤ V := by
    rw [← hs.preimage_unitOpen]
    exact fun _ hm => hle (hi hm)
  simpa only [inf_eq_right.mpr le] using (hs.pull f).isAffineOpen_inf ha

lemma Big.pull_isAffineHom (h : Big L) (f : Y ⟶ X) [IsDominant f] {U : X.Opens}
    (hU : genericPoint X ∈ U) [IsAffineHom (f ∣_ U)] :
    Big (f.lineMap L) := by
  obtain ⟨W, ha, hx, hi⟩ := exists_isAffineOpen_mem_and_subset hU
  change W ≤ U at hi
  refine h.pull_small f hx ?_ (le_refl _)
  have a : IsAffineOpen (U.ι ⁻¹ᵁ W) := by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, U.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    exact ha
  have a' := a.preimage (f ∣_ U)
  have i : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := fun _ hm => hi hm
  rwa [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage,
    ← (f ⁻¹ᵁ U).ι.isAffineOpen_iff_of_isOpenImmersion,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr i] at a'

end OAI.NumberTheory.Vojta.Geometry
