module

public import OAI.NumberTheory.Langlands.Witt.Laurent.Fil
public import OAI.NumberTheory.Langlands.WittVector.Unit

/-! # Order function on the rational Witt ring -/

noncomputable section
public section
namespace OAI.NumberTheory.Langlands.Witt.Laurent
open AG

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable {x y : Laurent p R} {a b : ℤ}

lemma exists_ord (x : Laurent p R) :
    ∃ o : WithTop ℤ, ∀ a : ℤ, a ≤ o ↔ x.Fil a := by
  by_cases hx : x = 0
  · exact ⟨⊤, by simp [hx]⟩
  obtain ⟨c, hc⟩ := x.exists_fil
  have hex : ∃ a, x.digit a ≠ 0 := by
    by_contra! h
    exact hx (ext_digit fun a => by rw [h, digit_zero])
  obtain ⟨b, hb, hb'⟩ := Int.exists_least_of_bdd
    ⟨c, fun _ h => le_of_not_gt (fun hi => h (hc _ hi))⟩ hex
  refine ⟨b, fun a => ?_⟩
  rw [WithTop.coe_le_coe]
  exact ⟨fun h i hi => not_not.mp fun hn => (hi.trans_le h).not_ge (hb' i hn),
    fun h => le_of_not_gt fun hab => hb (h b hab)⟩

/-- Index of the first nonzero digit (or `⊤` if none). -/
def ord (x : Laurent p R) : WithTop ℤ := x.exists_ord.choose

lemma le_ord_iff : ↑a ≤ x.ord ↔ x.Fil a := x.exists_ord.choose_spec a

lemma le_ord_iff_forall {d : WithTop ℤ} :
    d ≤ x.ord ↔ ∀ a : ℤ, a ≤ d → x.Fil a := by
  simp only [← le_ord_iff]
  constructor
  · exact fun h a ha => ha.trans h
  · intro h
    generalize x.ord = o at *
    cases o with
    | top => exact le_top
    | coe b =>
      cases d with
      | top => exact False.elim ((lt_add_one b).not_ge
          (WithTop.coe_le_coe.mp (h _ le_top)))
      | coe a => exact h _ le_rfl

@[simp] lemma ord_eq_top : x.ord = ⊤ ↔ x = 0 := by
  rw [← top_le_iff, le_ord_iff_forall]
  exact ⟨fun h => eq_zero_of_fil fun _ => h _ le_top, by rintro rfl; simp⟩

@[simp] lemma ord_zero : (0 : Laurent p R).ord = ⊤ := ord_eq_top.mpr rfl

lemma ord_eq_iff : x.ord = ↑a ↔ x.Fil a ∧ x.digit a ≠ 0 := by
  have h : x.ord = ↑a ↔ ↑a ≤ x.ord ∧ ¬ ↑(a+1) ≤ x.ord := by
    cases x.ord with
    | top => simp
    | coe => simp only [WithTop.coe_eq_coe, WithTop.coe_le_coe]; omega
  rw [h, le_ord_iff, le_ord_iff, fil_succ_iff]
  tauto

lemma exists_ord_eq (hx : x ≠ 0) : ∃ a : ℤ, x.ord = ↑a := by
  cases h : x.ord with
  | top => exact (hx (ord_eq_top.mp h)).elim
  | coe a => exact ⟨a, rfl⟩

@[simp] lemma ord_neg : (-x).ord = x.ord := by
  apply le_antisymm <;> rw [le_ord_iff_forall]
  · exact fun _ h => neg_fil.mp (le_ord_iff.mp h)
  · exact fun _ h => (le_ord_iff.mp h).neg

lemma min_ord_le_ord_add (x y : Laurent p R) :
    min x.ord y.ord ≤ (x+y).ord := by
  rw [le_ord_iff_forall]
  exact fun _ h => (le_ord_iff.mp (le_min_iff.mp h).1).add (le_ord_iff.mp (le_min_iff.mp h).2)

lemma add_ord_le_ord_mul (x y : Laurent p R) :
    x.ord + y.ord ≤ (x*y).ord := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨a, ha⟩ := exists_ord_eq hx
  obtain ⟨b, hb⟩ := exists_ord_eq hy
  rw [ha, hb, ← WithTop.coe_add, le_ord_iff]
  exact (ord_eq_iff.mp ha).1.mul (ord_eq_iff.mp hb).1

lemma ord_pz_mul (x : Laurent p R) (a : ℤ) :
    (pz p R a * x).ord = ↑a + x.ord := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨b, hb⟩ := exists_ord_eq hx
  rw [hb, ← WithTop.coe_add, ord_eq_iff, fil_pz_mul, digit_pz_mul]
  simpa using ord_eq_iff.mp hb

@[simp] lemma ord_one [Nontrivial R] : (1 : Laurent p R).ord = 0 :=
  ord_eq_iff.mpr ⟨one_fil, by simp [digit_one]⟩

@[simp] lemma ord_pz [Nontrivial R] (a : ℤ) :
    (pz p R a).ord = ↑a := by
  simpa using ord_pz_mul (1 : Laurent p R) a

@[simp] lemma ord_p [Nontrivial R] : (p : Laurent p R).ord = 1 := by
  simpa using ord_pz (p := p) (R := R) 1

lemma ord_mul [NoZeroDivisors R] (x y : Laurent p R) :
    (x*y).ord = x.ord + y.ord := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨a, ha⟩ := exists_ord_eq hx
  obtain ⟨b, hb⟩ := exists_ord_eq hy
  rw [ha, hb, ← WithTop.coe_add, ord_eq_iff]
  obtain ⟨h, h'⟩ := ord_eq_iff.mp ha
  obtain ⟨g, g'⟩ := ord_eq_iff.mp hb
  exact ⟨h.mul g, by rw [h.digit_mul g]; exact mul_ne_zero h' g'⟩

instance [NoZeroDivisors R] : NoZeroDivisors (Laurent p R) :=
  ⟨fun {x y} h => by rw [← ord_eq_top, ord_mul] at h; simpa using h⟩

instance [IsDomain R] : IsDomain (Laurent p R) :=
  NoZeroDivisors.to_isDomain _

instance [Nontrivial R] : CharZero (Laurent p R) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective


section map
variable {S : Type*} [CommRing S] [PerfectRing S p] [ZeroCast S p]

lemma ord_le_ord_map (f : R →+* S) (x : Laurent p R) :
    x.ord ≤ (map f x).ord :=
  le_ord_iff_forall.mpr fun _ h => (le_ord_iff.mp h).map f

lemma ord_map {f : R →+* S} (hf : Function.Injective f) (x : Laurent p R) :
    (map f x).ord = x.ord :=
  le_antisymm (le_ord_iff_forall.mpr fun _ h => (fil_map_iff hf).mp (le_ord_iff.mp h))
    (ord_le_ord_map f x)

@[simp] lemma ord_frob (x : Laurent p R) : (frob x).ord = x.ord :=
  ord_map (pfrobEquiv R p).injective x
end map

variable {k : Type*} [Field k] [PerfectRing k p] [ZeroCast k p]

lemma isField : IsField (Laurent p k) where
  exists_pair_ne := ⟨_, _, zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel {x} h := by
    obtain ⟨a, ha⟩ := exists_ord_eq h
    obtain ⟨hd, hd'⟩ := ord_eq_iff.mp ha
    obtain ⟨w, rfl⟩ := fil_iff.mp hd
    rw [digit_pz_of] at hd'
    have hwu := (WittVector.isUnit_iff_coeff_zero w).mpr (isUnit_iff_ne_zero.mpr hd')
    exact ((isUnit_pz a).mul (hwu.map of)).exists_right_inv

instance : Field (Laurent p k) := isField.toField


lemma ord_inv_of_ord {x : Laurent p k} (h : x.ord = ↑a) :
    (x⁻¹).ord = ↑(-a) := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  obtain ⟨b, hb⟩ := exists_ord_eq (inv_ne_zero hx)
  have ht := ord_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, ord_one, h, hb, ← WithTop.coe_add] at ht
  have : 0 = a + b := WithTop.coe_eq_coe.mp ht
  simpa [show b = -a by omega] using hb

lemma ord_inv (x : Laurent p k) : (x⁻¹).ord = -x.ord := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, ha⟩ := exists_ord_eq hx
  rw [ord_inv_of_ord ha, ha]
  rfl

end OAI.NumberTheory.Langlands.Witt.Laurent
