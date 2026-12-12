module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence

/-!
# Normal pairs

Two objects are normal if their directed defects are bounded and right-
continuous at shift zero. Normality is an equivalence relation. Its classes are
order-convex sublattices, and grading preserves normality.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

variable {x y z u v : LimitState B X} {s t : ℝ}

local notation "H" => RealGerm B.U
local notation "ofR" => algebraMap ℝ H

/-! ## Locality -/

@[refl, simp]
theorem Local.refl (x : LimitState B X) : Local x x :=
  ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

theorem Local.symm (h : Local x y) : Local y x :=
  ⟨h.finite', h.finite⟩

omit [StateSpace.Facts] in
private theorem fin_mono {a b : H}
    (ha : ∃ c, a ≤ ofR c) (h : b ≤ a) : ∃ c, b ≤ ofR c :=
  ha.imp fun _ => h.trans

omit [StateSpace.Facts] in
private theorem fin_add {a b : H}
    (ha : ∃ c, a ≤ ofR c) (hb : ∃ c, b ≤ ofR c) :
    ∃ c, a + b ≤ ofR c := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨d, hd⟩ := hb
  exact ⟨c+d, by rw [map_add]; exact add_le_add hc hd⟩

theorem Local.trans (h : Local x y) (k : Local y z) : Local x z :=
  ⟨fin_mono (fin_add h.finite k.finite) (D_triangle ..),
    fin_mono (fin_add k.finite' h.finite') (D_triangle ..)⟩

theorem Local.D_real (h : Local x y) : ofR (D x y).toReal = D x y := by
  obtain ⟨c, hc⟩ := h.finite
  symm
  have h' : ofR 0 ≤ D x y := (map_zero _).trans_le (D_nonneg ..)
  rw [← x.represents.D_eq y.represents] at hc h' ⊢
  exact trim_bounded h' hc

/-! ## Fee -/

theorem fee_via_sup (hs : 0 ≤ s) :
    fee x y s = D (x ⊔ y) (x.shift (-s) ⊔ y) := by
  rw [D_of_le (sup_le_sup_right (shift_le x (neg_nonpos.mpr hs)) y),
    length_sup x y, length_sup, add_sub_add_left_eq_sub]
  rfl

theorem fee_via_inf (hs : 0 ≤ s) :
    fee x y s = D (x ⊓ y.shift s) (x ⊓ y) := by
  rw [D_of_le (inf_le_inf_left x (le_shift y hs)), length_inf x _, length_inf,
    sub_sub_sub_cancel_left, ← D_shift x (y.shift s) (-s), shift_neg_cancel]
  rfl

theorem fee_nonneg (hs : 0 ≤ s) : 0 ≤ fee x y s := by
  rw [fee_via_sup hs]
  exact D_nonneg ..

theorem fee_le : fee x y s ≤ D x y :=
  sub_le_self _ (D_nonneg ..)

theorem fee_mono_left (hs : 0 ≤ s) (h : x ≤ y) (z : LimitState B X) :
    fee x z s ≤ fee y z s := by
  rw [fee_via_inf hs, fee_via_inf hs]
  simpa only [← inf_assoc, inf_right_comm y _ x, inf_eq_right.mpr h] using
    D_inf_right (y ⊓ z.shift s) (y ⊓ z) x

theorem fee_anti_right (hs : 0 ≤ s) (h : x ≤ y) (z : LimitState B X) :
    fee z y s ≤ fee z x s := by
  rw [fee_via_sup hs, fee_via_sup hs]
  simpa only [sup_assoc, sup_eq_right.mpr h] using D_sup_right (z ⊔ x) (z.shift (-s) ⊔ x) y

theorem fee_sup_of_le (hs : 0 ≤ s) (h : z ≤ y) :
    fee (x ⊔ z) y s = fee x y s := by
  rw [fee, fee, D_sup_left_of_le h, shift_sup,
    D_sup_left_of_le ((shift_le _ (neg_nonpos.mpr hs)).trans h)]

theorem fee_inf_of_le (hs : 0 ≤ s) (h : x ≤ z) :
    fee x (y ⊓ z) s = fee x y s := by
  rw [fee, fee, D_inf_right_of_le h,
    D_inf_right_of_le ((shift_le _ (neg_nonpos.mpr hs)).trans h)]

private theorem fee_chain (hs : 0 ≤ s) (hy : y ≤ x) (hz : z ≤ y) :
    fee x z s ≤ fee x y s + fee y z s := by
  -- splitting x−s∨z at y.
  let p := x.shift (-s) ⊔ z
  have h₁ : p ⊔ y = x.shift (-s) ⊔ y := by rw [show p = _ from rfl, sup_assoc, sup_eq_right.mpr hz]
  have h₂ : y.shift (-s) ⊔ z ≤ p ⊓ y :=
    le_inf (sup_le_sup_right (shift_mono_left hy _) z) (sup_le (shift_le _ (neg_nonpos.mpr hs)) hz)
  have hv := valuation p y
  have hl := length_mono h₂
  rw [h₁, length_sup] at hv
  change length (_ ⊔ _) ≤ _ at hl
  rw [length_sup] at hl
  have hp : length p = length z + D (x.shift (-s)) z := length_sup ..
  rw [fee, fee, fee, D_of_le (hz.trans hy), D_of_le hy, D_of_le hz]
  linarith

theorem fee_triangle (hs : 0 ≤ s) (x y z : LimitState B X) :
    fee x z s ≤ fee x y s + fee y z s := by
  let u := y ⊔ z
  refine (fee_mono_left hs (show x ≤ x ⊔ u from le_sup_left) z).trans ?_
  refine (fee_chain hs (show u ≤ x ⊔ u from le_sup_right) le_sup_right).trans ?_
  rw [fee_sup_of_le hs le_rfl, show fee u z s = fee y z s from fee_sup_of_le hs le_rfl]
  exact add_le_add_left (fee_anti_right hs le_sup_left x) _

theorem fee_mono (h : s ≤ t) : fee x y s ≤ fee x y t :=
  sub_le_sub_left (D_mono_left (shift_mono_right x (neg_le_neg h)) y) _

theorem fee_pack {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {a b : LimitState B Y} :
    fee (pack x a) (pack y b) s = fee x y s + fee a b s := by
  rw [fee, fee, fee, D_pack, shift_pack, D_pack]
  ring

theorem fee_shift (t : ℝ) : fee (x.shift t) (y.shift t) s = fee x y s := by
  rw [fee, fee, D_shift, shift_shift, add_comm, ← shift_shift, D_shift]

/-! ## Normality -/

theorem Soft.of_le (h : x ≤ y) : Soft x y :=
  fun ε hε => ⟨1, one_pos, fee_le.trans ((le_def.mp h).trans_le
    (by simpa using (algebraMap_strictMono H).monotone hε.le))⟩

theorem Soft.at_right (h : Soft x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), fee x y s ≤ ofR ε := by
  obtain ⟨s, hs, hc⟩ := h ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hs)] with t ht
  exact (fee_mono ht).trans hc

theorem Soft.trans (h : Soft x y) (k : Soft y z) : Soft x z := by
  intro ε hε
  obtain ⟨s, hs, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and
    ((h.at_right (half_pos hε)).and (k.at_right (half_pos hε)))).exists
  change 0 < s at hs
  refine ⟨s, hs, (fee_triangle hs.le x y z).trans ?_⟩
  exact (add_le_add h₁ h₂).trans (by rw [← map_add, add_halves])

@[refl, simp]
theorem Normal.refl (x : LimitState B X) : Normal x x :=
  ⟨.refl _, .of_le le_rfl, .of_le le_rfl⟩

theorem Normal.symm (h : Normal x y) : Normal y x :=
  ⟨h.toLocal.symm, h.soft', h.soft⟩

theorem Normal.locality (h : Normal x y) : Local x y := h.toLocal

theorem Normal.trans (h : Normal x y) (k : Normal y z) : Normal x z :=
  ⟨h.toLocal.trans k.toLocal, h.soft.trans k.soft, k.soft'.trans h.soft'⟩

variable {Y Z : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]
variable {p q : LimitState B Y}

theorem Soft.of_fee_le (h : Soft x y) (hf : ∀ s : ℝ, 0 ≤ s → fee p q s ≤ fee x y s) :
    Soft p q :=
  fun ε hε =>
    let ⟨s, hs, h⟩ := h ε hε
    ⟨s, hs, (hf s hs.le).trans h⟩

private theorem easy_normal (hp : p ≤ q) (h : Normal x y) (hd : D q p ≤ D x y)
    (hf : ∀ s : ℝ, 0 ≤ s → fee q p s ≤ fee x y s) : Normal p q :=
  ⟨⟨⟨0, by rw [le_def.mp hp, map_zero]⟩, fin_mono h.finite hd⟩, .of_le hp, h.soft.of_fee_le hf⟩

theorem Normal.middle (h : Normal x y) (hx : x ≤ z) (hy : z ≤ y) :
    Normal x z :=
  easy_normal hx h.symm (D_mono_left hy x) (fun _ hs => fee_mono_left hs hy x)

theorem Normal.between (h : Normal x y) (k : Normal x z)
    (hy : y ≤ u) (hz : u ≤ z) : Normal x u :=
  h.trans ((h.symm.trans k).middle hy hz)

theorem Normal.inf (h : Normal x y) (k : Normal x z) : Normal x (y ⊓ z) := by
  rw [inf_comm]
  refine h.trans (easy_normal (p := z ⊓ y) inf_le_right (h.symm.trans k) ?_ ?_).symm
  · exact (D_inf_right_of_le le_rfl _).le
  · exact fun _ hs => (fee_inf_of_le hs le_rfl).le

theorem Normal.sup (h : Normal x y) (k : Normal x z) : Normal x (y ⊔ z) :=
  k.trans (easy_normal le_sup_right (h.symm.trans k)
    (D_sup_left_of_le le_rfl _).le (fun _ hs => (fee_sup_of_le hs le_rfl).le))

theorem Normal.geo (h : Normal x y) (k : Normal x z) (t : I) : Normal x (LimitState.geo y z t) :=
  (h.inf k).between (h.sup k) (le_geo inf_le_left inf_le_right t)
    (geo_le le_sup_left le_sup_right t)

theorem Normal.preserve (f : LimitState B X → LimitState B Y)
    (hd : ∀ x y, D (f x) (f y) ≤ D x y)
    (hf : ∀ x y s, 0 ≤ s → fee (f x) (f y) s ≤ fee x y s)
    (h : Normal x y) : Normal (f x) (f y) :=
  ⟨⟨fin_mono h.finite (hd ..), fin_mono h.finite' (hd ..)⟩,
    h.soft.of_fee_le (hf x y), h.soft'.of_fee_le (hf y x)⟩

theorem Normal.shift (h : Normal x y) (t : ℝ) : Normal (x.shift t) (y.shift t) :=
  h.preserve (·.shift t) (fun _ _ => (D_shift ..).le)
    (fun _ _ _ _ => (fee_shift _).le)

section grade
variable {e : ∀ i, X i ≃ Y i × Z i}

theorem fee_gradeQuotient (he : Tile e) (hs : 0 ≤ s) :
    fee (gradeQuotient e x) (gradeQuotient e y) s ≤ fee x y s := by
  rw [fee_via_inf hs, fee_via_inf hs, ← gradeQuotient_shift he,
    ← gradeQuotient_inf he, ← gradeQuotient_inf he]
  exact D_gradeQuotient he _ _

theorem fee_gradeKernel (he : Tile e) (hs : 0 ≤ s) :
    fee (gradeKernel e x) (gradeKernel e y) s ≤ fee x y s := by
  rw [fee_via_sup hs, fee_via_sup hs, ← gradeKernel_shift he,
    ← gradeKernel_sup he, ← gradeKernel_sup he]
  exact D_gradeKernel he _ _

theorem Normal.gradeQuotient (h : Normal x y) (he : Tile e) :
    Normal (LimitState.gradeQuotient e x) (LimitState.gradeQuotient e y) :=
  h.preserve _ (D_gradeQuotient he) (fun _ _ _ => fee_gradeQuotient he)

theorem Normal.gradeKernel (h : Normal x y) (he : Tile e) :
    Normal (LimitState.gradeKernel e x) (LimitState.gradeKernel e y) :=
  h.preserve _ (D_gradeKernel he) (fun _ _ _ => fee_gradeKernel he)

end grade

theorem Normal.pack (h : Normal x y) (k : Normal p q) :
    Normal (LimitState.pack x p) (LimitState.pack y q) := by
  apply Normal.trans (y := LimitState.pack y p)
  · refine h.preserve (LimitState.pack · p) (by simp [D_pack]) (fun a b s hs => ?_)
    rw [fee_pack]
    exact add_le_of_nonpos_right (fee_le.trans (D_self p).le)
  · refine k.preserve (LimitState.pack y) (by simp [D_pack]) (fun a b s hs => ?_)
    rw [fee_pack]
    exact add_le_of_nonpos_left (fee_le.trans (D_self y).le)

theorem normal_pack : Normal (pack x p) (pack y q) ↔ Normal x y ∧ Normal p q :=
  ⟨fun h => ⟨by simpa using h.gradeQuotient Tile.refl, by simpa using h.gradeKernel Tile.refl⟩,
    fun h => h.1.pack h.2⟩

theorem normal_reflect
    (h : Normal p q)
    (d₁ : D x y ≤ D p q)
    (d₂ : D y x ≤ D q p)
    (s₁ : ∀ s : ℝ, 0 ≤ s → D (p.shift (-s)) q ≤ D (x.shift (-s)) y)
    (s₂ : ∀ s : ℝ, 0 ≤ s → D (q.shift (-s)) p ≤ D (y.shift (-s)) x) :
    Normal x y :=
  ⟨⟨fin_mono h.finite d₁, fin_mono h.finite' d₂⟩,
   h.soft.of_fee_le (fun _ hs => sub_le_sub d₁ (s₁ _ hs)),
   h.soft'.of_fee_le (fun _ hs => sub_le_sub d₂ (s₂ _ hs))⟩

theorem fee_le_mass (hs : 0 ≤ s) : fee x y s ≤ ofR s * B.mass X := by
  rw [fee_via_sup hs]
  refine (D_sup_right ..).trans ?_
  rw [D_of_le (shift_le x (neg_nonpos.mpr hs)), length_shift, map_neg]
  exact le_of_eq (by ring)

theorem soft_of_mass {c : ℝ} (hc : B.mass X ≤ ofR c) : Soft x y := by
  have hc' : 0 ≤ c := (algebraMap_strictMono H).le_iff_le.mp (by
    rw [map_zero]
    exact (B.mass_nonneg X).trans hc)
  intro ε hε
  let s := ε/(c + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨s, hs, (fee_le_mass hs.le).trans ?_⟩
  have hs' : 0 ≤ ofR s := by simpa using (algebraMap_strictMono H).monotone hs.le
  refine (mul_le_mul_of_nonneg_left hc hs').trans ?_
  rw [← map_mul]
  refine (algebraMap_strictMono H).monotone ?_
  have : s * (c + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem normal_of_mass (x y : LimitState B X) {c : ℝ} (hc : B.mass X ≤ ofR c) :
    Normal x y := by
  have finite (x y : LimitState B X) : ∃ a, D x y ≤ ofR a := by
    obtain ⟨l, u, hx, hy⟩ := exists_band_pair x y
    refine ⟨(u - l) * c, ((D_mono_left hx.upper y).trans (D_anti_right hy.lower _)).trans ?_⟩
    rw [D_of_le (hx.lower.trans hx.upper), length_anchor, length_anchor, ← sub_mul,
      ← map_sub, map_mul]
    exact mul_le_mul_of_nonneg_left hc
      (by simpa using (algebraMap_strictMono H).monotone (sub_nonneg.mpr hx.ordered))
  exact ⟨⟨finite .., finite ..⟩, soft_of_mass hc, soft_of_mass hc⟩

theorem Here.geo (hx : Here x y) (hy : Here x z) (t : I) : Here x (LimitState.geo y z t) :=
  ⟨hx.band.geo hy.band t, hx.normal.geo hy.normal t⟩

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
