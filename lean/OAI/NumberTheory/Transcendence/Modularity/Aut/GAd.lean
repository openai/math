module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GUnits
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GRestricted
public import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-!
# Finite adeles and GL₂ over ℚ

Use the usual restricted products over the primes. Also
`GLQr` is the group of positive determinant rational matrices in GL₂.
Here `GLAd.detAbs` is finite idelic absolute value of determinant,
with values in ℚˣ.

Level groups `GLAd.Kp,K1,K0` defined via prime decomposition of N:
use for N nonzero (at N=0 this just yields the same as at 1).
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Modularity

noncomputable section

open Matrix Matrix.GeneralLinearGroup
open Filter Topology
open scoped RestrictedProduct MatrixGroups

namespace GLq

variable (q : Nat.Primes)

theorem co_K : (K q).IsCO := ⟨isCompact_K q,isOpen_K q⟩

theorem co_Kp (n) : (Kp q n).IsCO := (co_K q).of_le (isOpen_Kp ..) (Kp_le ..)

theorem co_K0 (n) : (K0 q n).IsCO :=
  (co_K q).of_le
    ((K0 q n).isOpen_of_mem_nhds (mem_of_superset (co_Kp q n).nhds (Kp_le_K0 ..)))
    (K0_le ..)

theorem co_K1 (n) : (K1 q n).IsCO :=
  (co_K q).of_le
    ((K1 q n).isOpen_of_mem_nhds (mem_of_superset (co_Kp q n).nhds (Kp_le_K1 ..)))
    (K1_le ..)

theorem co_I : (I q).IsCO := co_K0 q 1

@[expose] def O : Subring ℚ_[q] := PadicInt.subring q
def Ostar : Subgroup ℚ_[q]ˣ := (uq q).range

theorem mem_O (x) : x ∈ O q ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem mem_Ostar (x) : x ∈ Ostar q ↔ ‖x.val‖ = 1 := uq_range ..

theorem set_O : (O q : Set ℚ_[q]) = Metric.closedBall 0 1 := by ext; simp [mem_O]

theorem isOpen_O : IsOpen (O q : Set ℚ_[q]) := by
  rw [set_O]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

theorem co_Ostar : (Ostar q).IsCO := by
  change ((uq q).range).IsCO
  exact ⟨isCompact_range (continuous_uq q),(openEmbedding_uq q).isOpen_range⟩

instance : Fact (∀ q : Nat.Primes, IsOpen (O q : Set ℚ_[q])) := ⟨isOpen_O⟩
instance : Fact (∀ q : Nat.Primes, IsOpen (Ostar q : Set ℚ_[q]ˣ)) := ⟨fun q => (co_Ostar q).isOpen⟩

theorem valuation_nat (m : ℕ) :
    (m : ℚ_[q]).valuation = m.factorization q := by
  rw [Padic.valuation_natCast,Nat.factorization_def m q.prop]

theorem norm_nat_eq {m : ℕ} (hm : m ≠ 0) :
    ‖(m : ℚ_[q])‖ = r q ^ m.factorization q := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm),valuation_nat,r_def,
    zpow_neg,zpow_natCast,inv_pow]

theorem eventually_factorization (m : ℕ) :
    ∀ᶠ q : Nat.Primes in cofinite, m.factorization q = 0 := by
  have hin : Function.Injective (fun q : Nat.Primes => q.val) := Subtype.val_injective
  refine hin.tendsto_cofinite.eventually (show ∀ᶠ n in cofinite, m.factorization n = 0 from ?_)
  exact m.factorization.support.finite_toSet.subset (fun _ h =>
    Finsupp.mem_support_iff.mpr h)

theorem eventually_le (x : ℚ) :
    ∀ᶠ q : Nat.Primes in cofinite, ‖(x : ℚ_[q])‖ ≤ 1 := by
  filter_upwards [eventually_factorization x.den] with q h
  rw [Rat.cast_def,norm_div,norm_nat_eq _ x.den_nz,h,pow_zero,div_one]
  simpa using (x.num : ℤ_[q]).property

theorem eventually_eq {x : ℚ} (hx : x ≠ 0) :
    ∀ᶠ q : Nat.Primes in cofinite, ‖(x : ℚ_[q])‖ = 1 := by
  filter_upwards [eventually_le x,eventually_le (x⁻¹)] with q h h'
  rwa [le_antisymm_iff,and_iff_right h,
    ← inv_le_one₀ (norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hx)), ← norm_inv, ← Rat.cast_inv]

end GLq

/-- Finite adeles of ℚ. -/
abbrev Af := Πʳ q : Nat.Primes, [ℚ_[q], GLq.O q]

/-- Finite ideles of ℚ. -/
abbrev Ifd := R.RP GLq.Ostar

/-- GL₂ finite adeles. -/
abbrev GLAd := R.RP GLq.K

abbrev GLQr : Type := GL(2, ℚ)⁺

namespace Af

@[expose] def rat : ℚ →+* Af where
  toFun x := ⟨fun _ => x,GLq.eventually_le x⟩
  map_zero' := RestrictedProduct.ext _ _ (fun _ => Rat.cast_zero)
  map_one' := RestrictedProduct.ext _ _ (fun _ => Rat.cast_one)
  map_add' _ _ := RestrictedProduct.ext _ _ (fun _ => Rat.cast_add _ _)
  map_mul' _ _ := RestrictedProduct.ext _ _ (fun _ => Rat.cast_mul _ _)

instance : Algebra ℚ Af := rat.toAlgebra

@[simp] theorem rat_apply (x q) : rat x q = x := by rfl
@[simp] theorem algebraMap_apply (x q) : algebraMap ℚ Af x q = x := by rfl

end Af

namespace Ifd

instance : LocallyCompactSpace Ifd := R.loc_compact _ GLq.co_Ostar
instance : SecondCountableTopology Ifd := R.secondCountable _

abbrev single := R.single GLq.Ostar

def rat : ℚˣ →* Ifd where
  toFun x := ⟨fun _ => Units.map (algebraMap ℚ _).toMonoidHom x,
    (GLq.eventually_eq x.ne_zero).mono fun q h => (GLq.mem_Ostar q _).mpr h⟩
  map_one' := RestrictedProduct.ext _ _ (fun q =>
    map_one (Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    map_mul (Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom) x y)

@[simp] theorem val_rat (x q) : (rat x q).val = (x.val : ℚ_[q]) := by rfl

def val : Ifd →* Af where
  toFun x := ⟨fun q => (x q).val,
    x.2.mono fun q h => (GLq.mem_O q _).mpr ((GLq.mem_Ostar q _).mp h).le⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp] theorem val_apply (x q) : val x q = (x q).val := by rfl

end Ifd

namespace GLAd

instance : LocallyCompactSpace GLAd := R.loc_compact _ GLq.co_K
instance : SecondCountableTopology GLAd := R.secondCountable _

abbrev single := R.single GLq.K

def rat : GL (Fin 2) ℚ →* GLAd where
  toFun x := ⟨fun _ => GeneralLinearGroup.map (algebraMap ℚ _) x, by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (fun j => GLq.eventually_le (x i j))),
      GLq.eventually_eq x.det.ne_zero] with q h d
    apply (GLq.mem_K q _).mpr
    rw [GeneralLinearGroup.map_det]
    exact ⟨h,d⟩⟩
  map_one' := RestrictedProduct.ext _ _ (fun q =>
    map_one (GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℚ_[q])))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    map_mul (GeneralLinearGroup.map (algebraMap ℚ ℚ_[q])) x y)

theorem rat_apply (x q) : rat x q = GeneralLinearGroup.map (algebraMap ℚ _) x := by rfl

@[simp] theorem rat_entry (x q i j) : rat x q i j = x i j := by rfl

def det : GLAd →* Ifd where
  toFun x := ⟨fun q => (x q).det, x.2.mono fun q h =>
    (GLq.mem_Ostar q _).mpr ((GLq.mem_K q _).mp h).2⟩
  map_one' := RestrictedProduct.ext _ _ (fun q =>
    map_one (GeneralLinearGroup.det (n := Fin 2) (R := ℚ_[q])))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    map_mul GeneralLinearGroup.det (x q) (y q))

@[simp] theorem det_apply (x q) : det x q = (x q).det := by rfl

@[simp] theorem det_rat (x) : det (rat x) = Ifd.rat x.det := by
  apply RestrictedProduct.ext; intro q
  rw [det_apply,rat_apply,GeneralLinearGroup.map_det]
  exact Units.ext (Ifd.val_rat ..).symm

def n : AddChar Af GLAd where
  toFun x := ⟨fun q => GLq.n q (x q), x.2.mono fun q h =>
    (GLq.n_mem_K ..).mpr ((GLq.mem_O q _).mp h)⟩
  map_zero_eq_one' := RestrictedProduct.ext _ _ (fun q => AddChar.map_zero_eq_one (GLq.n q))
  map_add_eq_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    AddChar.map_add_eq_mul (GLq.n q) (x q) (y q))

@[simp] theorem n_apply (x q) : n x q = GLq.n q (x q) := by rfl

def l : AddChar Af GLAd where
  toFun x := ⟨fun q => GLq.l q (x q), x.2.mono fun q h =>
    (GLq.l_mem_K ..).mpr ((GLq.mem_O q _).mp h)⟩
  map_zero_eq_one' := RestrictedProduct.ext _ _ (fun q => AddChar.map_zero_eq_one (GLq.l q))
  map_add_eq_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    AddChar.map_add_eq_mul (GLq.l q) (x q) (y q))

@[simp] theorem l_apply (x q) : l x q = GLq.l q (x q) := by rfl

def a : Ifd →* GLAd where
  toFun x := ⟨fun q => GLq.a q (x q), x.2.mono fun q h =>
    (GLq.a_mem_K ..).mpr ((GLq.mem_Ostar q _).mp h)⟩
  map_one' := RestrictedProduct.ext _ _ (fun q => map_one (GLq.a q))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    map_mul (GLq.a q) (x q) (y q))

@[simp] theorem a_apply (x q) : a x q = GLq.a q (x q) := by rfl

def d : Ifd →* GLAd where
  toFun x := ⟨fun q => GLq.d q (x q), x.2.mono fun q h =>
    (GLq.d_mem_K ..).mpr ((GLq.mem_Ostar q _).mp h)⟩
  map_one' := RestrictedProduct.ext _ _ (fun q => map_one (GLq.d q))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    map_mul (GLq.d q) (x q) (y q))

@[simp] theorem d_apply (x q) : d x q = GLq.d q (x q) := by rfl

def z : Ifd →* GLAd where
  toFun x := ⟨fun q => GLq.z q (x q), x.2.mono fun q h =>
    (GLq.z_mem_K ..).mpr ((GLq.mem_Ostar q _).mp h)⟩
  map_one' := RestrictedProduct.ext _ _ (fun q => map_one (GLq.z q))
  map_mul' x y := RestrictedProduct.ext _ _ (fun q =>
    map_mul (GLq.z q) (x q) (y q))

@[simp] theorem z_apply (x q) : z x q = GLq.z q (x q) := by rfl

def w : GLAd := rat (G2.w ℚ)

@[simp] theorem w_apply (q) : w q = GLq.w q := by rw [w,rat_apply,G2.map_w]

@[simp] theorem rat_n (x) : rat (G2.n ℚ x) = n (Af.rat x) := by
  apply RestrictedProduct.ext; intro q
  rw [rat_apply,G2.map_n,n_apply, Af.rat_apply]
  rfl

@[simp] theorem rat_l (x) : rat (G2.l ℚ x) = l (Af.rat x) := by
  apply RestrictedProduct.ext; intro q
  rw [rat_apply,G2.map_l,l_apply, Af.rat_apply]
  rfl

@[simp] theorem rat_a (x) : rat (G2.a ℚ x) = a (Ifd.rat x) := by
  apply RestrictedProduct.ext; intro q
  rw [rat_apply,G2.map_a,a_apply]
  exact congrArg _ (Units.ext (Ifd.val_rat ..).symm)

@[simp] theorem rat_d (x) : rat (G2.d ℚ x) = d (Ifd.rat x) := by
  apply RestrictedProduct.ext; intro q
  rw [rat_apply,G2.map_d,d_apply]
  exact congrArg _ (Units.ext (Ifd.val_rat ..).symm)

@[simp] theorem rat_z (x) : rat (G2.z ℚ x) = z (Ifd.rat x) := by
  apply RestrictedProduct.ext; intro q
  rw [rat_apply,G2.map_z,z_apply]
  exact congrArg _ (Units.ext (Ifd.val_rat ..).symm)

@[expose] def K : Subgroup GLAd := R.box GLq.K GLq.K

theorem K_eq : K = R.box GLq.K GLq.K := by rfl

theorem co_K : K.IsCO := R.box_co _ _ (.of_forall (fun _ => rfl)) GLq.co_K

instance : CompactSpace K := co_K.compactSpace

theorem mem_K (x) : x ∈ K ↔ ∀ q, x q ∈ GLq.K q := R.mem_box ..

@[simp] theorem single_mem_K (q x) : single q x ∈ K ↔ x ∈ GLq.K q := R.single_mem_box ..

variable (N : ℕ)

@[expose] def Kp : Subgroup GLAd :=
  R.box GLq.K (fun q => GLq.Kp q (N.factorization q))

theorem co_Kp : (Kp N).IsCO :=
  R.box_co _ _
    ((GLq.eventually_factorization N).mono fun _ h => by simp [h]) (fun _ => GLq.co_Kp ..)

theorem mem_Kp (x) : x ∈ Kp N ↔ ∀ q, x q ∈ GLq.Kp q (N.factorization q) :=
  R.mem_box ..

@[simp] theorem single_mem_Kp (q x) :
    single q x ∈ Kp N ↔ x ∈ GLq.Kp q (N.factorization q) := R.single_mem_box ..

theorem Kp_le : Kp N ≤ K := (R.box_le ..).mpr fun _ => GLq.Kp_le ..

@[simp] theorem Kp_one : Kp 1 = K := by ext; simp [mem_Kp,mem_K]

theorem Kp_anti [NeZero N] {M : ℕ} (h : M ∣ N) : Kp N ≤ Kp M :=
  (R.box_le ..).mpr fun _ => GLq.Kp_anti _ ((Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero (NeZero.ne N) h) (NeZero.ne N)).mpr h _)

@[expose] def K0 : Subgroup GLAd :=
  R.box GLq.K (fun q => GLq.K0 q (N.factorization q))

theorem co_K0 : (K0 N).IsCO :=
  R.box_co _ _
    ((GLq.eventually_factorization N).mono fun _ h => by simp [h]) (fun _ => GLq.co_K0 ..)

theorem mem_K0 (x) : x ∈ K0 N ↔ ∀ q, x q ∈ GLq.K0 q (N.factorization q) :=
  R.mem_box ..

@[simp] theorem single_mem_K0 (q x) :
    single q x ∈ K0 N ↔ x ∈ GLq.K0 q (N.factorization q) := R.single_mem_box ..

theorem K0_le : K0 N ≤ K := (R.box_le ..).mpr fun _ => GLq.K0_le ..

@[simp] theorem K0_one : K0 1 = K := by ext; simp [mem_K0,mem_K]

theorem K0_anti [NeZero N] {M : ℕ} (h : M ∣ N) : K0 N ≤ K0 M :=
  (R.box_le ..).mpr fun _ => GLq.K0_anti _ ((Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero (NeZero.ne N) h) (NeZero.ne N)).mpr h _)

@[expose] def K1 : Subgroup GLAd :=
  R.box GLq.K (fun q => GLq.K1 q (N.factorization q))

theorem co_K1 : (K1 N).IsCO :=
  R.box_co _ _
    ((GLq.eventually_factorization N).mono fun _ h => by simp [h]) (fun _ => GLq.co_K1 ..)

theorem mem_K1 (x) : x ∈ K1 N ↔ ∀ q, x q ∈ GLq.K1 q (N.factorization q) :=
  R.mem_box ..

@[simp] theorem single_mem_K1 (q x) :
    single q x ∈ K1 N ↔ x ∈ GLq.K1 q (N.factorization q) := R.single_mem_box ..

theorem K1_le : K1 N ≤ K := (R.box_le ..).mpr fun _ => GLq.K1_le ..

@[simp] theorem K1_one : K1 1 = K := by ext; simp [mem_K1,mem_K]

theorem K1_anti [NeZero N] {M : ℕ} (h : M ∣ N) : K1 N ≤ K1 M :=
  (R.box_le ..).mpr fun _ => GLq.K1_anti _ ((Nat.factorization_le_iff_dvd
    (ne_zero_of_dvd_ne_zero (NeZero.ne N) h) (NeZero.ne N)).mpr h _)

theorem Kp_le_K1 : Kp N ≤ K1 N := (R.box_le ..).mpr fun _ => GLq.Kp_le_K1 ..
theorem Kp_le_K0 : Kp N ≤ K0 N := (R.box_le ..).mpr fun _ => GLq.Kp_le_K0 ..
theorem K1_le_K0 : K1 N ≤ K0 N := (R.box_le ..).mpr fun _ => GLq.K1_le_K0 ..

theorem Kp_normal : K ≤ Subgroup.normalizer (Kp N : Set GLAd) := by
  intro x hx; rw [mem_K] at hx
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [mem_Kp,mem_Kp]
  exact forall_congr' fun q =>
    Subgroup.mem_normalizer_iff.mp (GLq.Kp_normal q _ (hx q)) (g q)

theorem Kp_basis : (𝓝 (1 : GLAd)).HasBasis (fun n => n ≠ 0) (fun n => ↑(Kp n)) := by
  refine ⟨fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨H,⟨hc,he,-⟩,hh⟩ := (R.box_basis _ GLq.co_K).mem_iff.mp hs
    choose m hm using fun q => show ∃ m, GLq.Kp q m ≤ H q by
      obtain ⟨m,_,h⟩ := (GLq.Kp_basis q).mem_iff.mp (hc q).nhds
      exact ⟨m,h⟩
    have hf : {q | H q ≠ GLq.K q}.Finite := he
    let n := ∏ q ∈ hf.toFinset, q.val ^ m q
    have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ q.prop.ne_zero)
    refine ⟨n,hn, Set.Subset.trans ?_ hh⟩
    apply (R.box_le ..).mpr
    intro q
    by_cases h : H q = GLq.K q
    · exact h.symm ▸ GLq.Kp_le ..
    · exact le_trans (GLq.Kp_anti _ ((q.prop.pow_dvd_iff_le_factorization hn).mp
        (Finset.dvd_prod_of_mem _ (hf.mem_toFinset.mpr h)))) (hm q)
  · rintro ⟨n,_,h⟩
    exact mem_of_superset (co_Kp n).nhds h

end GLAd

namespace GLQr

def ad : GLQr →* GLAd := GLAd.rat.comp GL(2,ℚ)⁺.subtype
def real : GLQr →* GL (Fin 2) ℝ :=
  (GeneralLinearGroup.map (algebraMap ℚ ℝ)).comp GL(2,ℚ)⁺.subtype

theorem ad_eq (g) : ad g = GLAd.rat g.val := by rfl

@[simp] theorem ad_entry (g q i j) : ad g q i j = g.val i j := by rfl
@[simp] theorem real_entry (g i j) : real g i j = g.val i j := by rfl

@[simp] theorem det_ad (g) : GLAd.det (ad g) = Ifd.rat g.val.det := GLAd.det_rat _

theorem det_real (g) :
    ((real g).det : ℝ) = (g.val.det.val : ℝ) := by
  rw [real,MonoidHom.comp_apply,GeneralLinearGroup.map_det]; rfl

theorem real_pos (g) : 0 < ((real g).det : ℝ) := by
  rw [det_real]
  exact Rat.cast_pos.mpr g.property

def sl : SL(2,ℤ) →* GLQr :=
  (SpecialLinearGroup.mapGL ℚ).codRestrict _ fun g => by
    change 0 < (_ : ℚˣ).val
    simp

@[simp] theorem sl_val (g) :
    (sl g).val = SpecialLinearGroup.mapGL ℚ g := by rfl

theorem sl_entry (g i j) : (sl g).val i j = g i j := by rfl

@[simp] theorem real_sl (g) :
    real (sl g) = SpecialLinearGroup.mapGL ℝ g := by
  ext i j
  rw [real_entry,sl_entry,Rat.cast_intCast]; rfl

theorem sl_ad_entry (g q i j) : ad (sl g) q i j = g i j := by
  rw [ad_entry,sl_entry,Rat.cast_intCast]

theorem injective_ad : Function.Injective ad := by
  intro x y h
  apply Subtype.ext
  ext i j
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact_mod_cast (ad_entry x q i j).symm.trans
    ((congrArg (fun g : GLAd => g q i j) h).trans (ad_entry y q i j))

theorem injective_real : Function.Injective real := by
  intro x y h
  apply Subtype.ext
  ext i j
  apply Rat.cast_injective (α := ℝ)
  rw [← real_entry,← real_entry,h]

theorem injective_sl : Function.Injective sl := by
  intro x y h
  ext i j
  apply Int.cast_injective (α := ℚ)
  rw [← sl_entry,← sl_entry,h]

end GLQr

namespace GLq

/-- Positive rational prime as unit in ℚ. -/
def prime (q : Nat.Primes) : ℚˣ :=
  Units.mk0 q.val (Nat.cast_ne_zero.mpr q.prop.ne_zero)

@[simp] theorem prime_val (q) : (prime q).val = q.val := by rfl

theorem norm_cast_prime (q p : Nat.Primes) :
    ‖((prime p).val : ℚ_[q])‖ = if q = p then r q else 1 := by
  rw [prime_val,Rat.cast_natCast,norm_nat_eq q p.prop.ne_zero,p.prop.factorization]
  rcases eq_or_ne p q with rfl | h
  · simp
  · have : p.val ≠ q.val := fun e => h (Subtype.ext e)
    simp [this,h.symm]

end GLq

namespace Ifd

theorem finite_terms (x : Ifd) :
    Function.HasFiniteMulSupport (fun q => GLq.prime q ^ (-GLq.ordq q (x q))) := by
  change ∀ᶠ q in cofinite, _
  filter_upwards [x.2] with q h
  rw [(GLq.ordq_zero q (x q)).mpr ((GLq.mem_Ostar ..).mp h),neg_zero,zpow_zero]

/-- Finite idele absolute value. -/
def abs : Ifd →* ℚˣ where
  toFun x := ∏ᶠ q, GLq.prime q ^ (-GLq.ordq q (x q))
  map_one' := by simp
  map_mul' x y := by
    simp only [RestrictedProduct.mul_apply, GLq.ordq_mul,neg_add,zpow_add]
    exact finprod_mul_distrib (finite_terms x) (finite_terms y)

theorem abs_def (x) : abs x = ∏ᶠ q, GLq.prime q ^ (-GLq.ordq q (x q)) := by rfl

theorem abs_pos (x) : 0 < (abs x).val := by
  rw [abs_def,finprod_eq_prod_of_mulSupport_subset _ (finite_terms x).coe_toFinset.ge,
    Units.coe_prod]
  apply Finset.prod_pos
  intro q _
  rw [Units.val_zpow_eq_zpow_val,GLq.prime_val]
  exact zpow_pos (Nat.cast_pos.mpr q.prop.pos) _

theorem norm_abs (x) (q : Nat.Primes) :
    ‖((abs x).val : ℚ_[q])‖ = ‖(x q).val‖⁻¹ := by
  rw [abs_def,finprod_eq_prod_of_mulSupport_subset _
    ((finite_terms x).coe_toFinset.ge.trans (Finset.subset_insert q _)),
    Units.coe_prod,Rat.cast_prod,norm_prod]
  simp only [Units.val_zpow_eq_zpow_val,Rat.cast_zpow,norm_zpow,GLq.norm_cast_prime]
  rw [Finset.prod_eq_single q]
  · rw [ite_eq_left rfl,zpow_neg,GLq.norm_ordq]
  · intro p _ h
    rw [ite_eq_right (Ne.symm h),one_zpow]
  · simp

def U : Subgroup Ifd := R.box _ GLq.Ostar

theorem co_U : U.IsCO := R.box_co _ _ (.of_forall (fun _ => rfl)) GLq.co_Ostar

theorem mem_U (x) : x ∈ U ↔ ∀ q, ‖(x q).val‖ = 1 := by
  simp [U,R.mem_box,GLq.mem_Ostar]

theorem abs_eq_one (x) : abs x = 1 ↔ x ∈ U := by
  rw [mem_U]
  constructor
  · intro h q
    rw [← inv_eq_one, ← norm_abs,h]
    simp
  · intro h
    have e := fun q => (GLq.ordq_zero ..).mpr (h q)
    simp [abs_def,e]

@[simp] theorem abs_single (q x) :
    abs (single q x) = GLq.prime q ^ (-GLq.ordq q x) := by
  rw [abs_def,finprod_eq_single]
  · rw [single,R.single_same]
  · intro p h; simp [single,h]

end Ifd

namespace GLAd

def detAbs : GLAd →* ℚˣ := Ifd.abs.comp det

theorem detAbs_eq (x) : detAbs x = Ifd.abs (det x) := by rfl

theorem detAbs_pos (x) : 0 < (detAbs x).val := by rw [detAbs_eq]; exact Ifd.abs_pos _

theorem det_K {x} (hx : x ∈ K) : det x ∈ Ifd.U :=
  (Ifd.mem_U _).mpr fun q => by
    rw [det_apply]
    exact ((GLq.mem_K ..).mp ((mem_K _).mp hx q)).2

theorem detAbs_K {x} (hx : x ∈ K) : detAbs x = 1 := by
  rw [detAbs_eq,Ifd.abs_eq_one]; exact det_K hx

end GLAd
