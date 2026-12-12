module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Digit positions and bands

Data conventions for *Arithmetic estimates* §E (also *p-adic Schanuel*). For flexibility we name even an empty band
by two endpoints; `≤` compares *endpoints*, so e.g. `[a,a)` needn't lie below `[b,b)`.
`DigitBand` means a whole list, indexed by real wires; no order on the wires is needed.
Base plays no role in this file. We also fix some conventions for temperatures and
exponential estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

@[ext] structure Region where
  lo : ℤ
  hi : ℤ
  le : lo ≤ hi
  deriving DecidableEq

namespace Region

variable (J K L : Region)

instance : PartialOrder Region where
  le J K := K.lo ≤ J.lo ∧ J.hi ≤ K.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Region.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

lemma le_iff : J ≤ K ↔ K.lo ≤ J.lo ∧ J.hi ≤ K.hi := Iff.rfl

def len (J : Region) : ℕ := (J.hi - J.lo).toNat

lemma len_int : (J.len : ℤ) = J.hi - J.lo := by
  have := J.le
  unfold len
  omega

lemma len_mono : Monotone len := by
  intro J K h
  rw [le_iff] at h
  unfold len
  omega

lemma len_zero : J.len = 0 ↔ J.lo = J.hi := by
  have := J.len_int
  omega

@[simps] def point (x : ℤ) : Region := ⟨x,x,le_rfl⟩

instance : Inhabited Region := ⟨point 0⟩

@[simp] lemma len_point (x : ℤ) : (point x).len = 0 := by simp [len]

@[simps] def radius (n : ℕ) : Region := ⟨-n,n,by omega⟩

@[simp] lemma len_radius (n : ℕ) : (radius n).len = 2*n := by
  have := (radius n).len_int
  simp only [radius_lo, radius_hi] at this
  omega

@[simp] lemma radius_le (m n : ℕ) : radius m ≤ radius n ↔ m ≤ n := by simp [le_iff]

open Filter

lemma eventually_radius : ∀ᶠ n in atTop, J ≤ radius n := by
  filter_upwards [eventually_ge_atTop ((-J.lo).toNat + J.hi.toNat)] with n hn
  simp only [le_iff, radius_lo, radius_hi]
  omega

@[simps] def shift (j : ℤ) (J : Region) : Region :=
  ⟨J.lo + j, J.hi + j, by have := J.le; omega⟩

@[simp] lemma len_shift (j : ℤ) : (J.shift j).len = J.len := by simp [len]

/-- J is the concatenation of K and L. Only nonempty pieces pinned. -/
def Parts (J K L : Region) : Prop :=
  J.len = K.len + L.len ∧
    (0 < K.len → J.lo = K.lo) ∧
    (0 < L.len → J.hi = L.hi)

lemma parts (h : J.lo = K.lo) (g : K.hi = L.lo) (e : L.hi = J.hi) :
    J.Parts K L := by
  have := J.len_int
  have := K.len_int
  have := L.len_int
  unfold Parts
  omega

lemma Parts.right_lo {J K L : Region} (p : J.Parts K L) (h : 0 < L.len) :
    J.lo + K.len = L.lo := by
  have := J.len_int
  have := L.len_int
  have := p.2.2 h
  have := p.1
  omega

lemma Parts.shift {J K L : Region} (p : J.Parts K L) (j : ℤ) :
    (J.shift j).Parts (K.shift j) (L.shift j) := by
  simpa [Parts] using p

@[simps] def low (J : Region) (c : ℤ) : Region :=
  ⟨J.lo, max J.lo (min J.hi c), le_max_left ..⟩

@[simps] def high (J : Region) (c : ℤ) : Region :=
  ⟨max J.lo (min J.hi c), J.hi, by have := J.le; omega⟩

lemma cut (c : ℤ) : J.Parts (J.low c) (J.high c) := parts _ _ _ rfl rfl rfl

lemma low_le (c : ℤ) : J.low c ≤ J := ⟨le_rfl, (J.high c).le⟩
lemma high_le (c : ℤ) : J.high c ≤ J := ⟨(J.low c).le, le_rfl⟩

lemma low_of_ge {c : ℤ} (h : J.hi ≤ c) : J.low c = J :=
  Region.ext rfl (by simp [min_eq_left h, J.le])

lemma high_of_le {c : ℤ} (h : c ≤ J.lo) : J.high c = J :=
  Region.ext (max_eq_left (le_trans (min_le_right ..) h)) rfl

lemma Parts.left_zero {J K : Region} (h : K.len = 0) :
    J.Parts K J := by simp [Parts, h]

lemma Parts.right_zero {J L : Region} (h : L.len = 0) :
    J.Parts J L := by simp [Parts, h]

lemma Parts.eq_right {J K L : Region} (p : J.Parts K L)
    (k : K.len = 0) (l : 0 < L.len) : J = L := by
  refine Region.ext ?_ (p.2.2 l)
  simpa [k] using p.right_lo l

lemma Parts.eq_left {J K L : Region} (p : J.Parts K L)
    (k : 0 < K.len) (l : L.len = 0) : J = K := by
  have := p.2.1 k
  refine Region.ext this ?_
  have := p.1
  have := J.len_int
  have := K.len_int
  omega

lemma Parts.cuts {J K L : Region} (p : J.Parts K L) (c : ℤ) :
    (J.low c).Parts (K.low c) (L.low c) ∧
    (J.high c).Parts (K.high c) (L.high c) := by
  have j := (J.cut c).1
  have k := (K.cut c).1
  have l := (L.cut c).1
  rcases Nat.eq_zero_or_pos K.len with k' | k' <;>
    rcases Nat.eq_zero_or_pos L.len with l' | l'
  · have := p.1
    unfold Parts
    omega
  · rw [p.eq_right k' l']
    exact ⟨left_zero (by omega), left_zero (by omega)⟩
  · rw [p.eq_left k' l']
    exact ⟨right_zero (by omega), right_zero (by omega)⟩
  have a := p.2.1 k'
  have b := p.2.2 l'
  have u := K.le
  have v := L.le
  have d : K.hi = L.lo := by have := p.right_lo l'; have := K.len_int; omega
  rcases le_total c K.hi with h | h
  · have f := L.high_of_le (h.trans d.le)
    have e : (J.low c).hi = (K.low c).hi := by
      simp only [low_hi]
      omega
    have e' := Region.ext (x := J.low c) (y := K.low c) a e
    refine ⟨e'.symm ▸ ?_, ?_⟩
    · rw [f] at l
      exact right_zero (by omega)
    · rw [f]
      exact parts _ _ _ e d b.symm
  · have f := K.low_of_ge h
    have e : (J.low c).hi = (L.low c).hi := by
      simp only [low_hi]
      omega
    have e' : J.high c = L.high c := Region.ext e b
    constructor
    · rw [f]
      exact parts _ _ _ a d e.symm
    · rw [e']
      rw [f] at k
      exact left_zero (by omega)

end Region

abbrev DigitBand (ι : Type) := ι → Region

variable {ι : Type}

/-- A common band as a ribbon. -/
def Region.all (J : Region) (ι : Type) : DigitBand ι := fun _ => J

/-- DigitBand of radius n. -/
def radial (n : ℕ) : DigitBand ι := (Region.radius n).all ι

@[simp] lemma Region.all_apply (J : Region) (i : ι) : J.all ι i = J := rfl
@[simp] lemma radial_apply (n : ℕ) (i : ι) : radial n i = Region.radius n := rfl

namespace DigitBand

def lo (B : DigitBand ι) (i : ι) := (B i).lo
def hi (B : DigitBand ι) (i : ι) := (B i).hi

def low (B : DigitBand ι) (c : ι → ℤ) : DigitBand ι := fun i => (B i).low (c i)
def high (B : DigitBand ι) (c : ι → ℤ) : DigitBand ι := fun i => (B i).high (c i)
def shift (c : ι → ℤ) (B : DigitBand ι) : DigitBand ι := fun i => (B i).shift (c i)
def append {κ : Type} (B : DigitBand ι) (C : DigitBand κ) : DigitBand (ι ⊕ κ) := Sum.elim B C

@[simp] lemma low_apply (B : DigitBand ι) (c : ι → ℤ) (i : ι) :
    B.low c i = (B i).low (c i) := rfl
@[simp] lemma high_apply (B : DigitBand ι) (c : ι → ℤ) (i : ι) :
    B.high c i = (B i).high (c i) := rfl
@[simp] lemma shift_apply (B : DigitBand ι) (c : ι → ℤ) (i : ι) :
    B.shift c i = (B i).shift (c i) := rfl

def Parts (B L H : DigitBand ι) : Prop := ∀ i, (B i).Parts (L i) (H i)

lemma cut (B : DigitBand ι) (c : ι → ℤ) : B.Parts (B.low c) (B.high c) :=
  fun _ => Region.cut _ _

lemma low_le (B : DigitBand ι) (c : ι → ℤ) : B.low c ≤ B := fun _ => Region.low_le ..
lemma high_le (B : DigitBand ι) (c : ι → ℤ) : B.high c ≤ B := fun _ => Region.high_le ..

lemma Parts.low {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ) :
    (B.low c).Parts (L.low c) (H.low c) := fun i => ((p i).cuts _).1
lemma Parts.high {B L H : DigitBand ι} (p : B.Parts L H) (c : ι → ℤ) :
    (B.high c).Parts (L.high c) (H.high c) := fun i => ((p i).cuts _).2

/-- Given `C ≤ B`, after cutting at `C.lo` this finishes the decomposition. -/
lemma finish {B C : DigitBand ι} (h : C ≤ B) :
    (B.high C.lo).Parts C (B.high C.hi) := by
  intro i
  simp only [high_apply, lo, hi]
  rcases h i with ⟨l,r⟩
  have := (C i).le
  exact Region.parts _ _ _ (by simp only [Region.high_lo]; omega)
    (by simp only [Region.high_lo]; omega) rfl

end DigitBand

open Filter

lemma radial_mono : Monotone (radial (ι := ι)) :=
  fun _ _ h _ => (Region.radius_le _ _).2 h

lemma DigitBand.eventually_radial [Finite ι] (B : DigitBand ι) :
    ∀ᶠ n in atTop, B ≤ radial n :=
  eventually_all.2 fun i => (B i).eventually_radius

/-- Cofinal symmetric exhaustion (finite number of wires). -/
lemma tendsto_radial [Finite ι] : Tendsto (radial (ι := ι)) atTop atTop :=
  tendsto_atTop.2 DigitBand.eventually_radial

instance : SemilatticeSup Region where
  sup J K := ⟨min J.lo K.lo, max J.hi K.hi,
    (min_le_left ..).trans (J.le.trans (le_max_left ..))⟩
  le_sup_left _ _ := ⟨min_le_left .., le_max_left ..⟩
  le_sup_right _ _ := ⟨min_le_right .., le_max_right ..⟩
  sup_le _ _ _ h g := ⟨le_min h.1 g.1, max_le h.2 g.2⟩

/-! ### Temperatures and quantitative conventions (for *Arithmetic estimates* §E) -/

@[ext] structure Therm where
  l : ℝ
  u : ℝ
  le : l ≤ u

def Therm.width (t : Therm) : ℝ := t.u - t.l

lemma Therm.width_nonneg (t : Therm) : 0 ≤ t.width := sub_nonneg.mpr t.le

@[simps] def Therm.unit : Therm := ⟨0, 1, by exact zero_le_one⟩

@[simps] def Therm.offset (t : Therm) (s : ℝ) : Therm :=
  ⟨t.l + s, t.u + s, by linarith [t.le]⟩

@[simp] lemma Therm.width_unit : Therm.unit.width = 1 := by simp [width]

@[simp] lemma Therm.width_offset (t : Therm) (s : ℝ) :
    (t.offset s).width = t.width := by simp [width]

abbrev Therm.Span (t : Therm) := Set.Icc t.l t.u

@[simps] def Therm.bottom (t : Therm) (s : t.Span) : Therm :=
  ⟨t.l, s, s.prop.1⟩

@[simps] def Therm.top (t : Therm) (s : t.Span) : Therm :=
  ⟨s, t.u, s.prop.2⟩

/-- Constants for an exponentially decreasing bound once n clears a certain offset.
Some estimates depend on a scale S, understood to be at least 1. Then
we allow the offset to grow like S **only if explicitly stated**; never the amplitude or
reciprocal decay rate. -/
structure Bond where
  delay : ℕ
  amp : ℝ
  rate : ℝ
  amp_nn : 0 ≤ amp
  rate_pos : 0 < rate

namespace Bond

variable (a b : Bond)

def fee (n : ℕ) : ℝ := a.amp * Real.exp (-a.rate * n)

def Ready (S : ℝ) (n : ℕ) : Prop := a.delay * max 1 S ≤ (n : ℝ)

variable {a b} {S S' : ℝ} {n n' : ℕ}

@[simp] lemma ready_one : a.Ready 1 n ↔ a.delay ≤ n := by simp [Ready]

lemma ready_eventually (a : Bond) (S : ℝ) : ∀ᶠ n in atTop, a.Ready S n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

lemma Ready.later (h : a.Ready S n) (g : n ≤ n') : a.Ready S n' :=
  le_trans h (by exact_mod_cast g)

lemma Ready.smaller (h : a.Ready S n) (g : S' ≤ S) : a.Ready S' n :=
  le_trans (mul_le_mul_of_nonneg_left (by gcongr) (by positivity)) h

lemma Ready.faster (h : a.Ready S n) (g : b.delay ≤ a.delay) : b.Ready S n :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast g) (by positivity)) h

lemma Ready.waited (h : a.Ready S n) : a.delay ≤ n := by
  have : (a.delay : ℝ) ≤ n :=
    le_trans (le_mul_of_one_le_right (by positivity) (le_max_left ..)) h
  exact_mod_cast this

lemma fee_nonneg (a : Bond) (n : ℕ) : 0 ≤ a.fee n :=
  mul_nonneg a.amp_nn (Real.exp_pos _).le

lemma fee_anti (a : Bond) : Antitone a.fee := by
  intro n m h
  unfold fee
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) a.amp_nn
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast h) (neg_nonpos.mpr a.rate_pos.le)

lemma tendsto_fee (a : Bond) : Tendsto a.fee atTop (nhds 0) := by
  have h : Tendsto (fun n : ℕ => -a.rate * n) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by simpa using a.rate_pos)
  simpa only [mul_zero] using! (Real.tendsto_exp_atBot.comp h).const_mul a.amp

instance : Inhabited Bond := ⟨0, 1, 1, zero_le_one, zero_lt_one⟩

instance : Preorder Bond where
  le a b := a.delay ≤ b.delay ∧ ∀ n, a.fee n ≤ b.fee n
  le_refl _ := ⟨le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, fun n => (h.2 n).trans (g.2 n)⟩

variable (a b)

instance : Add Bond where
  add a b := {
    delay := max a.delay b.delay
    amp := a.amp + b.amp
    rate := min a.rate b.rate
    amp_nn := add_nonneg a.amp_nn b.amp_nn
    rate_pos := lt_min a.rate_pos b.rate_pos
  }

@[simp] lemma delay_add : (a + b).delay = max a.delay b.delay := rfl

lemma fee_add (n : ℕ) : a.fee n + b.fee n ≤ (a + b).fee n := by
  unfold fee
  change _ ≤ (a.amp + b.amp) * Real.exp (-(min a.rate b.rate) * n)
  rw [add_mul]
  have := a.amp_nn
  have := b.amp_nn
  gcongr
  · exact min_le_left ..
  · exact min_le_right ..

lemma add_left : a ≤ a + b :=
  ⟨le_max_left .., fun n => (le_add_of_nonneg_right (b.fee_nonneg n)).trans (fee_add _ _ _)⟩
lemma add_right : b ≤ a + b :=
  ⟨le_max_right .., fun n => (le_add_of_nonneg_left (a.fee_nonneg n)).trans (fee_add _ _ _)⟩

instance : IsDirectedOrder Bond := ⟨fun a b => ⟨_, add_left a b, add_right a b⟩⟩

variable {a b}

@[simp] lemma ready_add : (a+b).Ready S n ↔ a.Ready S n ∧ b.Ready S n := by
  simp [Ready, max_mul_of_nonneg _ _ (show 0 ≤ max 1 S by positivity)]

end Bond

end OAI.NumberTheory.Transcendence.PeriodBounds
