module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Algebra.CharZero.Infinite

/- This construction uses Mathlib’s fractional ideals. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open scoped nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

/-- Finite places. -/
abbrev V := IsDedekindDomain.HeightOneSpectrum (𝓞 K)

variable {K}

namespace V
variable (v : V K)

def e : ℕ := v.asIdeal.ramificationIdx ℤ
def f : ℕ := v.asIdeal.inertiaDeg ℤ

lemma e_pos : 0 < v.e := Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := Ideal.inertiaDeg_pos ..

-- As in Zeta.Pr.of_max
def p : Nat.Primes :=
  ⟨(v.asIdeal.under ℤ).absNorm,
   (Int.prime_absNorm _).mpr (by
     have h : (v.asIdeal.under ℤ).IsMaximal := inferInstance
     exact (Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime)⟩

lemma under_eq : v.asIdeal.under ℤ = Ideal.span {(v.p.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

lemma p_eq_of_under_eq {p : Nat.Primes}
    (h : v.asIdeal.under ℤ = Ideal.span {(p.val : ℤ)}) : v.p = p := by
  apply Subtype.ext
  unfold V.p
  simp [h]

lemma mem_asIdeal_natCast (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.p.val ∣ n := by
  rw [← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton, ← v.under_eq]
  simp [Ideal.under]

def q : ℕ := v.asIdeal.absNorm

lemma q_eq : v.q = v.p.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma one_lt_q : 1 < v.q := v.q_eq.symm ▸ one_lt_pow₀ v.p.prop.one_lt v.f_pos.ne'
lemma q_pos : 0 < v.q := lt_trans zero_lt_one v.one_lt_q

end V

abbrev D (K : Type) [Field K] := V K →₀ ℤ

abbrev FI (K : Type) [Field K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ

namespace FI
open FractionalIdeal

def fac (I : FI K) : D K := Finsupp.ofSupportFinite (fun v ↦ count K v I.val) (finite_factors I.val)

lemma fac_apply (I : FI K) (v : V K) : I.fac v = count K v I.val := rfl

@[simp] lemma fac_one : fac (1 : FI K) = 0 := Finsupp.ext fun _ ↦ count_one ..
lemma fac_mul (I J : FI K) : (I * J : FI K).fac = I.fac + J.fac :=
  Finsupp.ext fun v ↦ count_mul K v I.ne_zero J.ne_zero

lemma fac_inj : Function.Injective (fac (K := K)) := by
  intro I J h
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  simp only [← fac_apply, h]

lemma fac_anti {I J : FI K} (h : I ≤ J) : J.fac ≤ I.fac :=
  fun v ↦ count_mono K v I.ne_zero h

end FI

namespace V

variable (v : V K)

def atom : D K := Finsupp.single v 1

omit [NumberField K] in
lemma atom_apply (w : V K) : v.atom w = if v = w then 1 else 0 := Finsupp.single_apply

omit [NumberField K] in
lemma atom_nn : 0 ≤ v.atom := Finsupp.single_nonneg.mpr zero_le_one

def atomFI : FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

lemma atomFI_fac : v.atomFI.fac = v.atom := by
  ext w
  rw [atom_apply]
  exact FractionalIdeal.count_maximal K w v

lemma atomFI_le : v.atomFI ≤ 1 := FractionalIdeal.coeIdeal_le_one

end V

namespace D
section
omit [NumberField K]

lemma atom_z (v : V K) (z : ℤ) : z • v.atom = Finsupp.single v z := by
  rw [V.atom, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma span_ind {motive : D K → Prop} (J : D K) (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (neg : ∀ I, motive I → motive (-I))
    (atom : ∀ v ∈ J.support, motive v.atom) : motive J := by
  conv => arg 1; rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z]
  induction J v using Int.induction_on with
  | zero => simpa using zero
  | succ _ ih => rw [add_smul, one_smul]; exact add _ _ ih (atom _ hv)
  | pred _ ih =>
    rw [sub_eq_add_neg, add_smul, neg_one_smul]
    exact add _ _ ih (neg _ (atom _ hv))

@[elab_as_elim]
lemma induction {motive : D K → Prop} (J : D K) (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (neg : ∀ I, motive I → motive (-I))
    (atom : ∀ v : V K, motive v.atom) : motive J :=
  span_ind J zero add neg (fun v _ ↦ atom v)

lemma pos_ind {motive : D K → Prop} {J : D K} (h : 0 ≤ J)
    (zero : motive 0)
    (add : ∀ I J, motive I → motive J → motive (I + J))
    (atom : ∀ v ∈ J.support, motive v.atom) : motive J := by
  conv => arg 1; rw [← Finsupp.sum_single J]
  unfold Finsupp.sum
  refine Finset.sum_induction _ motive add zero (fun v hv ↦ ?_)
  rw [← atom_z, ← Int.toNat_of_nonneg (h v), natCast_zsmul]
  induction (J v).toNat with
  | zero => simpa using zero
  | succ _ ih => rw [succ_nsmul]; exact add _ _ ih (atom _ hv)
end
end D

lemma FI.fac_inv (I : FI K) : fac I⁻¹ = -I.fac := by
  rw [eq_neg_iff_add_eq_zero, ← fac_mul, inv_mul_cancel, fac_one]

lemma FI.surj : Function.Surjective (fac (K := K)) := by
  intro J
  induction J using D.induction with
  | zero => exact ⟨1, fac_one⟩
  | add _ _ hi hj =>
    obtain ⟨I,rfl⟩ := hi
    obtain ⟨J,rfl⟩ := hj
    exact ⟨_, fac_mul I J⟩
  | neg _ hi =>
    obtain ⟨I,rfl⟩ := hi
    exact ⟨_, fac_inv I⟩
  | atom v => exact ⟨_, v.atomFI_fac⟩

namespace D

def fi (J : D K) : FI K := (FI.surj J).choose

@[simp] lemma fac_fi (J : D K) : J.fi.fac = J := (FI.surj J).choose_spec
@[simp] lemma fi_fac (I : FI K) : I.fac.fi = I := FI.fac_inj (fac_fi _)

@[simp] lemma fi_zero : (0 : D K).fi = 1 := FI.fac_inj (by simp)
lemma fi_add (I J : D K) : fi (I + J) = fi I * fi J := FI.fac_inj (by simp [FI.fac_mul])
lemma fi_neg (I : D K) : fi (-I) = I.fi⁻¹ := FI.fac_inj (by simp [FI.fac_inv])
lemma fi_sub (I J : D K) : fi (I-J) = fi I / fi J := by
  rw [sub_eq_add_neg,fi_add,fi_neg,div_eq_mul_inv]

lemma fi_atom (v : V K) : v.atom.fi = v.atomFI := FI.fac_inj (by simp [v.atomFI_fac])

local instance : MulLeftMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul hx (h hy)⟩
local instance : MulRightMono (FI K) :=
  ⟨fun _ _ _ h ↦ FractionalIdeal.mul_le.mpr fun _ hx _ hy ↦
   FractionalIdeal.mul_mem_mul (h hx) hy⟩

lemma fi_int {I : D K} (h : 0 ≤ I) : I.fi ≤ 1 :=
  pos_ind (motive := fun J ↦ J.fi ≤ 1) h (by simp)
    (by intros; rw [fi_add]; exact mul_le_one' (by assumption) (by assumption))
    (fun v _ ↦ by rw [fi_atom]; exact v.atomFI_le)

@[simp] lemma fi_le {I J : D K} : I.fi ≤ J.fi ↔ J ≤ I := by
  refine ⟨fun h ↦ by simpa using FI.fac_anti h, fun h ↦ ?_⟩
  have := fi_int (sub_nonneg.mpr h)
  rwa [fi_sub, div_le_one'] at this

/-- Corresponding fractional ideal as a lattice predicate (additive subgroup). -/
def lat (J : D K) : AddSubgroup K := (J.fi.val : Submodule (𝓞 K) K).toAddSubgroup

@[simp] lemma lat_le {I J : D K} : I.lat ≤ J.lat ↔ J ≤ I := fi_le
end D

-- As in Zeta.prin.
def FI.principal : Kˣ →* FI K where
  toFun x := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one' := Units.ext FractionalIdeal.spanSingleton_one
  map_mul' _ _ := Units.ext (FractionalIdeal.spanSingleton_mul_spanSingleton ..).symm

/-- Principal divisor, on all field elements with dummy 0 at 0. -/
def divisor (x : K) : D K := if h : x = 0 then 0 else (FI.principal (Units.mk0 x h)).fac

@[simp] lemma divisor_zero : divisor (0 : K) = 0 := dite_eq_left rfl

lemma fi_divisor (x : Kˣ) : (divisor (x : K)).fi = FI.principal x := by
  rw [divisor, dite_eq_right x.ne_zero, D.fi_fac]
  exact congrArg _ (Units.ext rfl)

@[simp] lemma divisor_one : divisor (1 : K) = 0 := by
  simpa using congrArg FI.fac (fi_divisor (1 : Kˣ))

lemma divisor_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x*y) = divisor x + divisor y := by
  simp [divisor,hx,hy,Units.mk0_mul,FI.fac_mul]

lemma lat_iff {I : D K} {x : K} (hx : x ≠ 0) :
    x ∈ I.lat ↔ I ≤ divisor x := by
  rw [← D.fi_le, divisor, dite_eq_right hx, D.fi_fac]
  exact FractionalIdeal.spanSingleton_le_iff_mem.symm

lemma lat_zero {x : K} : x ∈ (0 : D K).lat ↔ ∃ y : 𝓞 K, (y : K) = x := by
  unfold D.lat
  rw [D.fi_zero]
  exact FractionalIdeal.mem_one_iff (𝓞 K)⁰

lemma divisor_int (x : 𝓞 K) : 0 ≤ divisor (x : K) := by
  by_cases h : (x : K) = 0
  · simp [h]
  exact (lat_iff h).mp (lat_zero.mpr ⟨x,rfl⟩)

namespace V

variable (v : V K)

def ord (x : K) : ℤ := divisor x v

lemma ord_count {x : K} (hx : x ≠ 0) :
    v.ord x = FractionalIdeal.count K v (FractionalIdeal.spanSingleton _ x) := by
  rw [ord, divisor, dite_eq_right hx]
  rfl

omit [NumberField K] in
lemma atom_le {I : D K} (h : 0 ≤ I) : v.atom ≤ I ↔ 1 ≤ I v := by
  refine ⟨fun h ↦ by simpa [atom_apply] using h v, fun h' w ↦ ?_⟩
  rw [atom_apply]
  split
  · subst w; exact h'
  · exact h w

lemma mem_iff {x : 𝓞 K} (hx : (x : K) ≠ 0) :
    x ∈ v.asIdeal ↔ 0 < v.ord x := by
  have : (x : K) ∈ v.atom.lat ↔ x ∈ v.asIdeal := by
    unfold D.lat
    rw [D.fi_atom]
    refine (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰ (I := v.asIdeal)).trans
      ⟨?_, fun h ↦ ⟨x,h,rfl⟩⟩
    rintro ⟨y, hy, e⟩
    rwa [← Subtype.ext e]
  rw [← this, lat_iff hx, ord, Int.lt_iff_add_one_le, zero_add]
  exact v.atom_le (divisor_int x)

lemma ord_p_pos : 0 < v.ord v.p.val := by
  have ne : (v.p.val : K) ≠ 0 := Nat.cast_ne_zero.mpr v.p.prop.ne_zero
  simpa using (v.mem_iff (x := v.p.val) (by simpa using ne)).mp
    ((mem_asIdeal_natCast _ _).mpr dvd_rfl)

end V

def above (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Finset (V K) :=
  (divisor (p.val : K)).support.filter (fun v ↦ v.p = p)

@[simp] lemma mem_above {p : Nat.Primes} {v : V K} : v ∈ above K p ↔ v.p = p := by
  simp only [above, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  rintro rfl
  exact v.ord_p_pos.ne'

def over (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) : Finset (V K) :=
  S.biUnion (above K)

@[simp] lemma mem_over {S : Finset Nat.Primes} {v : V K} : v ∈ over K S ↔ v.p ∈ S := by
  simp [over]
