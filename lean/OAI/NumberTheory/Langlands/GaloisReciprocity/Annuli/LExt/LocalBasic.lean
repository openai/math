module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Laws

/-!
# Height, contacts and capped sums
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt

variable {p : ℕ} [Fact p.Prime] (K : LExt p)

lemma ht_strict : StrictMono K.ht := Ram.height_strictMono ℚ_[p] K

@[simp] lemma ht_zero : K.ht 0 = 0 := Ram.height_zero _ _

lemma ht_nonneg {c} (hc : 0 ≤ c) : 0 ≤ K.ht c := by simpa using K.ht_strict.monotone hc

lemma ht_pos {c} (hc : 0 < c) : 0 < K.ht c := by simpa using K.ht_strict hc

lemma tax_nonneg {c} (hc : 0 ≤ c) : 0 ≤ K.tax c :=
  mul_nonneg (by positivity) (K.ht_nonneg hc)

@[simp] lemma tax_zero : K.tax 0 = 0 := by simp [tax]

lemma ht_le_tax {c} (hc : 0 ≤ c) : K.ht c ≤ K.tax c := by
  exact le_mul_of_one_le_left (K.ht_nonneg hc)
    (by exact_mod_cast Nat.card_pos (α := K.tail c))

lemma contact_nonneg (i : K.G) : 0 ≤ K.contact i :=
  Ram.contactR_nonneg (K := ℚ_[p]) (L := K) i

@[simp] lemma contact_one : K.contact 1 = 0 := Ram.contactR_one

lemma touch_nonneg (i j : K.G) : 0 ≤ K.touch i j := K.contact_nonneg _

@[simp] lemma touch_self (i : K.G) : K.touch i i = 0 := by simp [touch]

lemma tail_anti : Antitone K.tail :=
  (Ram.upperPlus_antitone ℚ_[p] K).comp_monotone (fun _ _ h ↦ sub_le_sub_right h _)

lemma tail_le_left (c) : K.tail c ≤ K.left c := Ram.upperPlus_le_upper ℚ_[p] K _

lemma mem_tail {c} (hc : 0 ≤ c) (i : K.G) :
    i ∈ K.tail c ↔ (K.ht c : WithTop ℝ) < K.whole i :=
  Ram.mem_upperPlus_cost ℚ_[p] K i hc

lemma mem_left {c} (hc : 0 < c) (i : K.G) :
    i ∈ K.left c ↔ (K.ht c : WithTop ℝ) ≤ K.whole i :=
  Ram.mem_upper_cost ℚ_[p] K i hc

lemma coe_contact {i : K.G} (hi : i ≠ 1) :
    (K.contact i : WithTop ℝ) = K.whole i :=
  Ram.coe_contactR (K := ℚ_[p]) (L := K) hi

lemma mem_tail_contact {c} (hc : 0 ≤ c) {i : K.G} (hi : i ≠ 1) :
    i ∈ K.tail c ↔ K.ht c < K.contact i := by
  rw [K.mem_tail hc, ← K.coe_contact hi, WithTop.coe_lt_coe]

lemma outside {c} (hc : 0 ≤ c) {i : K.G} (hi : i ∉ K.tail c) :
    K.contact i ≤ K.ht c :=
  not_lt.mp (mt (K.mem_tail_contact hc (by rintro rfl; exact hi (K.tail c).one_mem)).mpr hi)

lemma outside_inertia {i : K.G} (hi : i ∉ K.tail 0) : K.contact i = 0 :=
  le_antisymm (by simpa using K.outside le_rfl hi) (K.contact_nonneg _)

lemma cap_of_ne (c) {i : K.G} (hi : i ≠ 1) :
    K.cap c i = min (K.ht c) (K.contact i) := by
  rw [cap, ← K.coe_contact hi, Ram.clip_coe]

@[simp] lemma whole_one : K.whole 1 = ⊤ := Ram.contact_one

@[simp] lemma cap_one (c) : K.cap c 1 = K.ht c := by simp [cap]

lemma cap_nonneg {c} (hc : 0 ≤ c) (i : K.G) : 0 ≤ K.cap c i := by
  obtain rfl | h := eq_or_ne i 1
  · simpa using K.ht_nonneg hc
  · rw [K.cap_of_ne _ h]
    exact le_min (K.ht_nonneg hc) (K.contact_nonneg _)

lemma cap_of_tail {c} (hc : 0 ≤ c) {i : K.G} (hi : i ∈ K.tail c) :
    K.cap c i = K.ht c := by
  rw [← WithTop.coe_inj, cap, Ram.coe_clip]
  exact min_eq_left ((K.mem_tail hc i).mp hi).le

lemma cap_of_left {c} (hc : 0 < c) {i : K.G} (hi : i ∈ K.left c) :
    K.cap c i = K.ht c := by
  rw [← WithTop.coe_inj, cap, Ram.coe_clip]
  exact min_eq_left ((K.mem_left hc i).mp hi)

lemma cap_outside {c} (hc : 0 ≤ c) {i : K.G} (hi : i ∉ K.tail c) :
    K.cap c i = K.contact i := by
  rw [K.cap_of_ne _ (by rintro rfl; exact hi (K.tail c).one_mem)]
  exact min_eq_right (K.outside hc hi)

lemma contact_le {c} (hc : 0 ≤ c) (ht : K.tail c = ⊥) (i : K.G) :
    K.contact i ≤ K.ht c := by
  obtain rfl | h := eq_or_ne i 1
  · simpa using K.ht_nonneg hc
  · exact K.outside hc (by simpa [ht])

variable {I : Type}

lemma sum_cut [Finite I] (s : I → Prop) (f : I → ℝ) :
    (∑ᶠ i : {i // s i}, f i) + (∑ᶠ i : {i // ¬ s i}, f i) = ∑ᶠ i, f i := by
  classical
  let := Fintype.ofFinite I
  simp_rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_subtype_add_sum_subtype s f

lemma sum_cut_le [Finite I] (s : I → Prop) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ᶠ i : {i // s i}, f i) ≤ ∑ᶠ i, f i :=
  (le_add_of_nonneg_right (finsum_nonneg fun _ ↦ hf _)).trans (sum_cut s f).le

lemma sum_const_eq [Finite I] {f : I → ℝ} {x} (hx : ∀ i, f i = x) :
    (∑ᶠ i, f i) = Nat.card I * x := by
  let := Fintype.ofFinite I
  simp [finsum_eq_sum_of_fintype, hx, Nat.card_eq_fintype_card]

lemma row_nonneg (c) : 0 ≤ K.row c := finsum_nonneg fun _ ↦ K.contact_nonneg _

lemma diff_nonneg : 0 ≤ K.diff := finsum_nonneg K.contact_nonneg

lemma row_le_diff (c) : K.row c ≤ K.diff :=
  sum_cut_le (· ∈ K.tail c) K.contact_nonneg

/-- Contact sum outside cutoff. -/
def out (c) := ∑ᶠ i : {i // i ∉ K.tail c}, K.contact i

lemma row_add_out (c) : K.row c + K.out c = K.diff :=
  sum_cut (· ∈ K.tail c) K.contact

lemma out_nonneg (c) : 0 ≤ K.out c := finsum_nonneg fun _ ↦ K.contact_nonneg _

lemma row_eq_zero {c} (ht : K.tail c = ⊥) : K.row c = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun i ↦ by
    rw [show i.val = 1 from by simpa [ht] using i.prop, K.contact_one]

section Theory

variable [Theory p]

lemma sum_tail_cap {c b} (hc : 0 ≤ c) (hb : c ≤ b) :
    (∑ᶠ i : K.tail c, K.cap b i) + K.out c = b := by
  have e : K.out c = ∑ᶠ i : {i // i ∉ K.tail c}, K.cap b i :=
    finsum_congr fun i ↦ (K.cap_outside (hc.trans hb)
      (fun h ↦ i.prop (K.tail_anti hb h))).symm
  rw [e]
  exact (sum_cut (· ∈ K.tail c) (K.cap b)).trans (K.sum_cap (hc.trans hb))

lemma tax_add_out {c} (hc : 0 ≤ c) : K.tax c + K.out c = c := by
  have e : ∑ᶠ i : K.tail c, K.cap c i = K.tax c :=
    sum_const_eq fun i ↦ K.cap_of_tail hc i.prop
  rw [← e]
  exact K.sum_tail_cap hc le_rfl

lemma out_le {c} (hc : 0 ≤ c) : K.out c ≤ c := by
  linarith [K.tax_nonneg hc, K.tax_add_out hc]

lemma tax_le {c} (hc : 0 ≤ c) : K.tax c ≤ c := by
  linarith [K.out_nonneg c, K.tax_add_out hc]

lemma row_eq {c} (hc : 0 ≤ c) : K.row c = K.diff - c + K.tax c := by
  linarith [K.tax_add_out hc, K.row_add_out c]

@[simp] lemma row_zero : K.row 0 = K.diff := by simp [K.row_eq le_rfl]

lemma diff_le {c} (hc : 0 ≤ c) (ht : K.tail c = ⊥) : K.diff ≤ c := by
  linarith [K.row_eq hc, K.row_eq_zero ht, K.tax_nonneg hc]

lemma left_tax_le {c} (hc : 0 < c) : Nat.card (K.left c) * K.ht c ≤ c := by
  calc
    _ = ∑ᶠ i : K.left c, K.cap c i :=
      (sum_const_eq fun i ↦ K.cap_of_left hc i.prop).symm
    _ ≤ ∑ᶠ i, K.cap c i := sum_cut_le (· ∈ K.left c) (K.cap_nonneg hc.le)
    _ = c := K.sum_cap hc.le

end Theory

namespace Cluster

variable {K} {c : ℝ} {g : I → Gp p} (h : K.Cluster c g)

include h

lemma mem (i : I) : K.proj (g i) ∈ K.tail c := h.range.subset (Set.mem_range_self i)

/-- Enumeration of strict subgroup. -/
def equiv : I ≃ K.tail c := Equiv.ofBijective
  (fun i ↦ ⟨K.proj (g i), h.mem i⟩)
  ⟨fun _ _ e ↦ h.inj (congrArg Subtype.val e),
   fun j ↦ by
    obtain ⟨i, hi⟩ := h.range.symm.subset j.prop
    exact ⟨i, Subtype.ext hi⟩⟩

lemma nonempty : Nonempty I := ⟨h.equiv.symm 1⟩

lemma card : Nat.card I = Nat.card (K.tail c) := Nat.card_congr h.equiv

lemma mul_mem (i j : I) : (K.proj (g i))⁻¹ * K.proj (g j) ∈ K.tail c :=
  (K.tail c).mul_mem ((K.tail c).inv_mem (h.mem _)) (h.mem _)

lemma mul_ne {i j} (hij : i ≠ j) : (K.proj (g i))⁻¹ * K.proj (g j) ≠ 1 :=
  fun e ↦ hij (h.inj (inv_mul_eq_one.mp e))

lemma lt_touch (hc : 0 ≤ c) {i j} (hij : i ≠ j) :
    K.ht c < K.touch (K.proj (g i)) (K.proj (g j)) :=
  (K.mem_tail_contact hc (h.mul_ne hij)).mp (h.mul_mem i j)

variable [Fintype I]

lemma sum_against (i : I) (f : K.G → ℝ) :
    ∑ j, f ((K.proj (g i))⁻¹ * K.proj (g j)) = ∑ᶠ k : K.tail c, f k := by
  rw [← finsum_eq_sum_of_fintype]
  exact finsum_comp_equiv (f := fun k : K.tail c ↦ f k)
    (h.equiv.trans (Equiv.mulLeft (h.equiv i)⁻¹))

lemma sum_touch (i : I) :
    ∑ j, K.touch (K.proj (g i)) (K.proj (g j)) = K.row c :=
  h.sum_against i K.contact

lemma sum_cap_le [Theory p] (i : I) {b} (hb : 0 ≤ b) :
    ∑ j, K.cap b ((K.proj (g i))⁻¹ * K.proj (g j)) ≤ b := by
  rw [h.sum_against]
  exact (sum_cut_le (· ∈ K.tail c) (K.cap_nonneg hb)).trans (K.sum_cap hb).le

end Cluster

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt
