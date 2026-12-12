module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Transfer
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Scales
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.NormTrace
import Mathlib.LinearAlgebra.Charpoly.Basic

/-!
# Lattice preliminaries for sampling

We equip `𝓞 F` with integral coordinates and extend to real coordinates
on `Arch F`. We also collect size and coprimality properties of the
absolute norm, and asymptotic divisor bounds.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

abbrev Iota (F : Type) [Field F] [NumberField F] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 F)

abbrev Lat (F : Type) [Field F] [NumberField F] := Iota F → ℤ
abbrev Vec (F : Type) [Field F] [NumberField F] := Iota F → ℝ

def dim (F : Type) [Field F] [NumberField F] := Fintype.card (Iota F)

theorem rank_eq : Module.finrank ℤ (𝓞 F) = dim F :=
  Module.finrank_eq_card_basis (RingOfIntegers.basis F)

theorem dim_pos : 0 < dim F := Fintype.card_pos
instance : NeZero (dim F) := ⟨dim_pos.ne'⟩

def coord : 𝓞 F ≃ₗ[ℤ] Lat F :=
  (RingOfIntegers.basis F).equivFun

def realVec : Lat F →+ Vec F where
  toFun n i := n i
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

@[simp] theorem realVec_apply (n : Lat F) (i) : realVec n i = n i := rfl

@[simp] theorem norm_realVec (n : Lat F) : ‖realVec n‖ = ‖n‖ := by
  rfl

section Arch
variable [IsTotallyComplex F]
open InfinitePlace

def toMixed : Arch F ≃ₗ[ℝ] mixedEmbedding.mixedSpace F where
  toFun x := (0, fun w => x w.val)
  invFun x w := x.2 ⟨w, IsTotallyComplex.isComplex w⟩
  left_inv _ := rfl
  right_inv _ := Prod.ext (funext fun w =>
    ((not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex _)) w.property).elim) rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl
  map_smul' _ _ := Prod.ext (smul_zero _).symm rfl

def vectors : Arch F ≃L[ℝ] Vec F :=
  (toMixed.trans (mixedEmbedding.latticeBasis F).equivFun).toContinuousLinearEquiv

@[simp] theorem vectors_im (x : 𝓞 F) :
    vectors (im x) = realVec (coord x) := by
  have e : toMixed (im x) = mixedEmbedding F (algebraMap _ _ x) :=
    Prod.ext (funext fun w =>
      ((not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex _)) w.property).elim) rfl
  ext i
  change (mixedEmbedding.latticeBasis F).repr (toMixed (im x)) i = _
  rw [e,mixedEmbedding.latticeBasis_repr_apply,integralBasis_repr_apply]
  simp
  rfl

end Arch

section
variable {E G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G]

theorem price_map (f : E →L[ℝ] G) (x : Fam E) :
    ‖f x‖ ≪[base] ‖x‖ :=
  Price.trans (.of_norm_le (always (f.le_opNorm x))) ((Price.refl _).const_mul _)

theorem comparable_map (f : E ≃L[ℝ] G) (x : Fam E) :
    ‖f x‖ ≍[base] ‖x‖ :=
  ⟨price_map f.toContinuousLinearMap x,
    (price_map f.symm.toContinuousLinearMap (f x)).congr_left (always (by simp))⟩
end

theorem comparable_coord [IsTotallyComplex F] (x : Fam (𝓞 F)) :
    ‖coord x‖ ≍[base] ‖im x‖ := by
  simpa using comparable_map vectors (im x)

/-! ## Absolute norm and coprimality -/

def Nm : 𝓞 F →*₀ ℕ where
  toFun x := Ideal.absNorm (Ideal.span {x})
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by rw [← Ideal.span_singleton_mul_span_singleton,map_mul]

theorem Nm_eq (x : 𝓞 F) : Nm x = (Algebra.norm ℤ x).natAbs :=
  Ideal.absNorm_span_singleton _

@[simp] theorem Nm_zero (x : 𝓞 F) : Nm x = 0 ↔ x = 0 := by
  simp [Nm]

theorem Nm_pos {x : 𝓞 F} (hx : x ≠ 0) : 0 < Nm x := Nat.pos_of_ne_zero (by simpa)

theorem dvd_Nm (x : 𝓞 F) : x ∣ (Nm x : 𝓞 F) :=
  Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)

open InfinitePlace in
theorem Nm_le (x : 𝓞 F) : (Nm x : ℝ) ≤ ‖im x‖ ^ dim F := calc
  _ = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [Nm_eq, prod_eq_abs_norm, ← Algebra.coe_norm_int]
    simp
  _ ≤ ∏ w : InfinitePlace F, ‖im x‖ ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg
      (by rw [← w.norm_embedding_eq]; exact norm_nonneg _) _) fun w _ => by
      rw [← w.norm_embedding_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (im x) w) _
  _ = _ := by rw [prod_pow_eq_pow_sum, sum_mult_eq, ← RingOfIntegers.rank, rank_eq]

theorem price_Nm (x : Fam (𝓞 F)) : ↑(Nm x) ≪[base] ‖im x‖ ^ dim F :=
  .of_le (always (Nat.cast_nonneg _)) (always (Nm_le _))

theorem cop_cast {R : Type*} [CommRing R] {m n : ℕ} (h : m.Coprime n) :
    IsCoprime (m : R) n := by
  simpa using h.isCoprime.map (Int.castRingHom R)

theorem cop_of_Nm {x y : 𝓞 F} (h : (Nm x).Coprime (Nm y)) : IsCoprime x y :=
  ((cop_cast h).of_isCoprime_of_dvd_left (dvd_Nm x)).of_isCoprime_of_dvd_right (dvd_Nm y)

theorem cop_iff_Nm (x : 𝓞 F) (n : ℕ) :
    IsCoprime x (n : 𝓞 F) ↔ (Nm x).Coprime n := by
  refine ⟨?_,fun h => (cop_cast h).of_isCoprime_of_dvd_left (dvd_Nm x)⟩
  rintro ⟨a,b,he⟩
  obtain ⟨r,e⟩ := Algebra.norm_one_add_smul (n:ℤ) (-b)
  have e' : 1 + (n:ℤ) • (-b) = a*x := by
    rw [← he]; simp; ring
  rw [e',map_mul] at e
  rw [Nm_eq]
  suffices IsCoprime (Algebra.norm ℤ x) (n:ℤ) by
    simpa using Int.isCoprime_iff_nat_coprime.mp this
  exact ⟨Algebra.norm ℤ a,-(Algebra.trace ℤ _ (-b) + r * n), by rw [e]; ring⟩

theorem cop_prime {p : ℕ} (hp : p.Prime) (x : 𝓞 F) :
    IsCoprime x (p : 𝓞 F) ↔ ¬ p ∣ Nm x := by
  rw [cop_iff_Nm,Nat.coprime_comm,hp.coprime_iff_not_dvd]

/-- In any short enough interval of translates of x,
a prime divides the norm only boundedly often. -/
theorem few_bad {p : ℕ} (hp : p.Prime) (x : 𝓞 F) (s : Finset ℕ)
    (hs : ∀ i ∈ s, i < p ∧ p ∣ Nm (x+(i:𝓞 F))) :
    #s ≤ dim F := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Algebra.lmul ℤ _ (-x)
  let φ := Int.castRingHom (ZMod p)
  by_contra! h
  refine (f.charpoly_monic.map φ).ne_zero
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : s => φ i.val) ?_ ?_ ?_)
  · intro i j e
    simp only [map_natCast] at e
    exact Subtype.ext (by simpa only [ZMod.val_natCast_of_lt (hs _ i.property).1,
      ZMod.val_natCast_of_lt (hs _ j.property).1] using congrArg ZMod.val e)
  · intro i
    have hd := (hs _ i.property).2
    rw [Nm_eq,← Int.natCast_dvd_natCast, Int.dvd_natAbs] at hd
    rw [Polynomial.eval_map_apply]
    change (Int.cast _ : ZMod p) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, LinearMap.eval_charpoly]
    rw [Algebra.norm_apply, map_add, add_comm, map_natCast] at hd
    simpa only [f, map_neg, sub_neg_eq_add, map_natCast] using hd
  · exact lt_of_le_of_lt Polynomial.natDegree_map_le (by
      simpa [LinearMap.charpoly_natDegree,rank_eq])

/-! ## More on coordinates -/

theorem coord_dvd (x : 𝓞 F) (n : ℕ) :
    (n : 𝓞 F) ∣ x ↔ ∀ i, (n : ℤ) ∣ coord x i := by
  constructor
  · rintro ⟨y,rfl⟩ i
    rw [← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]
    exact dvd_mul_right ..
  · intro h
    choose y hy using h
    refine ⟨coord.symm y,coord.injective ?_⟩
    rw [← nsmul_eq_mul,map_nsmul,coord.apply_symm_apply]
    ext i
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact hy i

theorem zero_of_dvd_small {x : 𝓞 F} {n : ℕ} (h : (n : 𝓞 F) ∣ x)
    (hx : ‖coord x‖ < n) : x = 0 := by
  apply coord.injective
  rw [map_zero]
  refine funext fun i => Int.eq_zero_of_abs_lt_dvd ((coord_dvd ..).mp h i) ?_
  have := lt_of_le_of_lt (norm_le_pi_norm _ i) hx
  rw [Int.norm_eq_abs] at this
  exact_mod_cast this

def floorVec (v : Vec F) : Lat F := fun i => ⌊v i⌋

@[simp] theorem floor_realVec (n : Lat F) : floorVec (realVec n) = n := by
  ext; simp [floorVec]

theorem floor_error (v : Vec F) : ‖v - realVec (floorVec v)‖ < 1 :=
  (pi_norm_lt_iff one_pos).mpr fun i => by
    change |v i - ⌊v i⌋| < 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact Int.fract_lt_one _

theorem floor_add (v : Vec F) (n : Lat F) :
    floorVec (v + realVec n) = floorVec v + n := by
  ext; simp [floorVec]

def box (F : Type) [Field F] [NumberField F] (n : ℕ) : Finset (𝓞 F) :=
  (Fintype.piFinset (fun _ => Icc (-(n:ℤ)) n)).map coord.symm.toEquiv.toEmbedding

theorem mem_box {x : 𝓞 F} {n : ℕ} :
    x ∈ box F n ↔ ‖coord x‖ ≤ n := by
  rw [box, mem_map_equiv, pi_norm_le_iff_of_nonempty, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  change coord x i ∈ _ ↔ _
  rw [mem_Icc, Int.norm_eq_abs, abs_le]
  norm_cast

theorem card_box (n : ℕ) : #(box F n) = (2*n+1)^dim F := by
  rw [box, card_map, Fintype.card_piFinset, prod_const, card_univ, Int.card_Icc]
  congr 1
  omega

theorem card_box_price {n : Fam ℕ} {C : Cut} {r : Fam ℝ}
    (hr : 1 ≪[C] r) (hn : ↑n ≪[C] r) :
    ↑(#(box F n)) ≪[C] r ^ dim F := by
  simp only [card_box, Nat.cast_pow, Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  exact ((hn.const_mul _).add hr).pow _

theorem price_card_of_dense_bound (s : Fam (Finset (𝓞 F))) {C : Cut} {r : Fam ℝ}
    (hr : 1 ≪[C] r)
    (h : ∀ x : Fam (𝓞 F), Ev (x ∈ s) → ‖coord x‖ ≪[C] r) :
    ↑(#s) ≪[C] r ^ dim F := by
  by_cases hs : Ev s.Nonempty
  · obtain ⟨x,hx,hm⟩ := ev_max hs (fun x => ‖coord x‖)
    let n : Fam ℕ := ⌈‖coord x‖⌉₊
    have hc : Ev (#s ≤ #(box F n)) := hm.mono fun _ hi =>
      card_le_card fun y hy => mem_box.mpr ((hi _ hy).trans (Nat.le_ceil _))
    refine Price.trans (.of_le (always (Nat.cast_nonneg _)) (hc.mono fun _ => Nat.cast_le.mpr))
      (card_box_price hr ?_)
    exact Price.trans (.of_le (always (Nat.cast_nonneg _))
      (always (Nat.ceil_lt_add_one (norm_nonneg _)).le)) ((h x hx).add hr)
  · exact price_zero ((ev_not.mpr hs).mono fun _ hi => by simpa using hi)

/-! ## Balanced sequences -/

/-- Archimedean image normalized at scale r. -/
def scaled (x : 𝓞 F) (r : ℝ) := r⁻¹ • im x

section
omit [NumberField F]
@[simp] theorem scaled_one (x : 𝓞 F) : scaled x 1 = im x := by simp [scaled]

theorem scaled_mul (x y : 𝓞 F) (r s : ℝ) :
    scaled (x*y) (r*s) = scaled x r * scaled y s := by
  rw [scaled,mul_inv,map_mul,scaled,scaled,mul_smul]
  rw [smul_mul_assoc, mul_smul_comm]

theorem scaled_prod {ι : Type*} (t : Finset ι) (x : ι → 𝓞 F) (r : ι → ℝ) :
    scaled (∏ i ∈ t, x i) (∏ i ∈ t, r i) = ∏ i ∈ t, scaled (x i) (r i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [prod_insert hi,prod_insert hi,prod_insert hi, scaled_mul, ih]

/-- Has a unit limit after scaling. -/
def Balanced (x : Fam (𝓞 F)) (r : Fam ℝ) : Prop :=
  ∃ u, (∀ w, u w ≠ 0) ∧ ToLimit (scaled x r) u

end

namespace Balanced

variable {x y : Fam (𝓞 F)} {r s : Fam ℝ}

theorem nonzero (h : Balanced x r) : Ev (x ≠ 0 ∧ r ≠ 0) := by
  obtain ⟨u,hu,hl⟩ := h
  let w := Classical.arbitrary (InfinitePlace F)
  filter_upwards [(tendsto_pi_nhds.mp hl w).eventually_ne (hu w)] with i hi
  constructor <;> intro e <;> simp [scaled,e] at hi

theorem ne (h : Balanced x r) : Ev (x ≠ 0) := (ev_and.mp h.nonzero).1
theorem scale_ne (h : Balanced x r) : Ev (r ≠ 0) := (ev_and.mp h.nonzero).2

theorem scaled_bound (h : Balanced x r) : ‖scaled x r‖ ≪[base] 1 := by
  obtain ⟨_,_,hl⟩ := h
  exact Price.norm_of_tendsto hl

theorem im_bound (h : Balanced x r) : ‖im x‖ ≪[base] r := by
  have hs := h.scaled_bound
  simp only [scaled,norm_smul,norm_inv,Real.norm_eq_abs] at hs
  price [hs,h.scale_ne]

theorem scaled_inv (h : Balanced x r) : ‖(scaled x r)⁻¹‖ ≪[base] 1 := by
  obtain ⟨u,hu,hl⟩ := h
  exact Price.norm_of_tendsto (a := u⁻¹)
    (tendsto_pi_nhds.mpr fun w => (tendsto_pi_nhds.mp hl w).inv₀ (hu w))

theorem im_inv (h : Balanced x r) : ‖(im x)⁻¹‖ ≪[base] r⁻¹ := by
  have e : Ev ((scaled x r)⁻¹ = r • (im x)⁻¹) :=
    always (by intro; ext1; simp [scaled,Complex.real_smul,mul_comm])
  have hs : ‖r • (im x)⁻¹‖ ≪[base] 1 :=
    h.scaled_inv.congr_left (e.mono fun _ => congrArg _)
  simp only [norm_smul,Real.norm_eq_abs] at hs
  price [hs,h.scale_ne]

theorem coord_bound [IsTotallyComplex F] (h : Balanced x r) :
    ‖coord x‖ ≪[base] r :=
  (comparable_coord x).1.trans h.im_bound

theorem norm_bound (h : Balanced x r) : ↑(Nm x) ≪[base] r ^ dim F :=
  (price_Nm x).trans (h.im_bound.pow _)

omit [NumberField F]

theorem mul (hx : Balanced x r) (hy : Balanced y s) :
    Balanced (x*y) (r*s) := by
  obtain ⟨u,hu,hl⟩ := hx
  obtain ⟨v,hv,hl'⟩ := hy
  exact ⟨u*v,fun w => mul_ne_zero (hu w) (hv w),
    by simp only [scaled_mul]; exact hl.mul hl'⟩

theorem const {a : 𝓞 F} (ha : a ≠ 0) : Balanced a 1 :=
  ⟨_, im_ne ha, by simp only [scaled_one]; exact tendsto_const_nhds⟩

theorem prod {ι : Type*} {t : Finset ι} {a : Fam (ι → 𝓞 F)} {b : Fam (ι → ℝ)}
    (h : ∀ i ∈ t, Balanced (a i) (b i)) :
    Balanced (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const one_ne_zero
  | insert _ _ hi ih =>
    simp only [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem congr (h : Balanced x r) (e : Ev (x = y)) : Balanced y r := by
  obtain ⟨u,hu,hl⟩ := h
  exact ⟨_,hu,hl.congr' (e.mono fun _ he => congrArg (fun z => scaled z r) he)⟩

end Balanced

/-! ## Roughness -/

/-- No small prime divides the norm. -/
def Rough [Step] (x : 𝓞 F) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ Z → ¬ p ∣ Nm x

theorem z_ge_two [Step] : 2 ≤ Z := by
  have hT : T ≠ 0 := NeZero.ne _
  exact le_trans (show 2 ≤ B from le_self_pow₀ (by decide) hT)
    (le_trans (show B ≤ P from le_self_pow₀ (Nat.pos_of_neZero _) hT)
      (le_self_pow₀ (Nat.pos_of_neZero _) hT))

namespace Rough
variable [Step] {x y : 𝓞 F}

theorem ne (h : Rough x) : x ≠ 0 := by
  rintro rfl
  exact h 2 Nat.prime_two z_ge_two (by simp)

theorem one : Rough (1 : 𝓞 F) := by
  intro p hp _
  simpa using hp.not_dvd_one

theorem mul (hx : Rough x) (hy : Rough y) : Rough (x*y) := by
  intro p hp h
  rw [map_mul,hp.dvd_mul,not_or]
  exact ⟨hx p hp h,hy p hp h⟩

theorem prod {ι : Type*} {s : Finset ι} {a : ι → 𝓞 F}
    (h : ∀ i ∈ s, Rough (a i)) : Rough (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | insert _ _ hi ih =>
    rw [prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem cop (h : Rough x) {n : ℕ} (hn : 0 < n) (hn' : n ≤ Z) :
    IsCoprime x (n : 𝓞 F) :=
  (cop_iff_Nm ..).mpr (Nat.coprime_of_dvd fun p hp hd hd' =>
    h p hp ((Nat.le_of_dvd hn hd').trans hn') hd)

theorem cop_of_small (h : Rough x) (hy : y ≠ 0) (hy' : Nm y ≤ Z) : IsCoprime x y :=
  (h.cop (Nm_pos hy) hy').of_isCoprime_of_dvd_right (dvd_Nm _)

theorem gt_of_dvd (h : Rough x) {d : ℕ} (hd : d ∣ Nm x) (hd' : d ≠ 1) : Z < d := by
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nm_pos h.ne)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd'
  exact lt_of_not_ge fun hlo => h p hp ((Nat.le_of_dvd hd0 hpd).trans hlo) (hpd.trans hd)

end Rough

def primes (x : 𝓞 F) : Finset ℕ := (Nm x).primeFactors

theorem mem_primes {x : 𝓞 F} (hx : x ≠ 0) {p : ℕ} :
    p ∈ primes x ↔ p.Prime ∧ p ∣ Nm x := by
  simp [primes,Nat.mem_primeFactors,hx]

theorem cop_of_disjoint {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Disjoint (primes x) (primes y)) : IsCoprime x y :=
  cop_of_Nm (Nat.coprime_of_dvd fun _ hp hd hd' =>
    disjoint_left.mp h ((mem_primes hx).mpr ⟨hp,hd⟩) ((mem_primes hy).mpr ⟨hp,hd'⟩))

theorem pow_primeFactors_le (a n : ℕ) (hn : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, a ≤ p) :
    a ^ #n.primeFactors ≤ n := by
  rw [← prod_const]
  exact (prod_le_prod h).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    (Nat.prod_primeFactors_dvd n))

theorem price_primeFactors {n : Fam ℕ} (hm : ↑n ≪[power ↑X] 1) :
    ↑(#n.primeFactors) ≪[base] ↑T^4 := by
  by_cases hn : Ev (n ≠ 0)
  · have h : Ev (2 ^ #n.primeFactors ≤ n) := hn.mono fun _ hi =>
      pow_primeFactors_le _ _ hi fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
    have h' : ((2:ℝ)^#n.primeFactors) ≪[power ↑X] 1 :=
      Price.trans (.of_le (always (by intro; positivity))
        (h.mono fun _ hi => by exact_mod_cast hi)) hm
    have hl := log_of_polynomial (always (one_le_pow₀ one_le_two)) h'
    simp only [Real.log_pow] at hl
    price [hl,Real.log_pos one_lt_two]
  · exact price_zero ((ev_not.mpr hn).mono fun _ hi => by simp [not_not.mp hi])

theorem rough_primes {x : Fam (𝓞 F)} (h : Ev (Rough x))
    (hm : ↑(Nm x) ≪[power ↑X] 1) :
    ↑(#(primes x)) ≪[base] ↑T := by
  apply rough_exponent _ hm
  exact h.mono fun _ hi => by
    exact_mod_cast pow_primeFactors_le Z _ (Nm_pos hi.ne).ne' fun p hp =>
      let ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      (hi.gt_of_dvd hd hp.ne_one).le

/-! ## Divisor bounds -/

section
open UniqueFactorizationMonoid

private theorem factor_len [Step] {x : 𝓞 F} (h : Rough x) :
    Z ^ (normalizedFactors (Ideal.span {x})).card ≤ Nm x := by
  let I := Ideal.span {x}
  let m := (normalizedFactors I).map Ideal.absNorm
  have hI : I ≠ 0 := by simpa [I,Ideal.zero_eq_bot] using h.ne
  have hm : Z ^ m.card ≤ m.prod := by
    apply Multiset.pow_card_le_prod
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp ha
    exact (h.gt_of_dvd (map_dvd Ideal.absNorm (dvd_of_mem_normalizedFactors hj))
      (fun e => (prime_of_normalized_factor _ hj).ne_one
        (by simpa using Ideal.absNorm_eq_one_iff.mp e))).le
  rw [show m.prod = Nm x by
    rw [show m = _ from rfl, ← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hI]
    rfl] at hm
  simpa only [m,Multiset.card_map] using hm

private theorem divisors_le {I : Ideal (𝓞 F)} (hI : I ≠ 0)
    (s : Finset (Ideal (𝓞 F))) (hs : ∀ j ∈ s, j ∣ I) :
    #s ≤ 2 ^ (normalizedFactors I).card := by
  classical
  rw [← Multiset.card_powerset]
  apply le_trans _ (Multiset.toFinset_card_le _)
  apply le_trans _ (card_image_le (f := Multiset.prod))
  refine card_le_card fun j hj => mem_image.mpr ?_
  have hj' := ne_zero_of_dvd_ne_zero hI (hs _ hj)
  exact ⟨normalizedFactors j,Multiset.mem_toFinset.mpr
    (Multiset.mem_powerset.mpr
      ((dvd_iff_normalizedFactors_le_normalizedFactors hj' hI).mp (hs _ hj))),
    Ideal.prod_normalizedFactors_eq_self hj'⟩

theorem modest_divisors {x : Fam (𝓞 F)} (h : Ev (Rough x))
    (hm : ↑(Nm x) ≪[power ↑X] 1)
    (s : Fam (Finset (Ideal (𝓞 F)))) (hs : Ev (∀ j ∈ s, j ∣ Ideal.span {x})) :
    ↑(#s) ≪[modest] 1 := by
  let n : Fam ℕ := (normalizedFactors (Ideal.span {x})).card
  have hn : ↑n ≪[base] ↑T :=
    rough_exponent (h.mono fun _ hi => by exact_mod_cast factor_len hi) hm
  refine Price.trans (.of_le (always (Nat.cast_nonneg _)) ?_)
    (modest_const_pow hn zero_lt_two)
  filter_upwards [h,hs] with i hi hi'
  have hI : Ideal.span {x} ≠ 0 := by simpa [Ideal.zero_eq_bot] using hi.ne
  exact_mod_cast divisors_le hI s hi'

variable [IsTotallyComplex F]

/-- Few associates if balanced at same scale. -/
theorem bounded_associates (s : Fam (Finset (𝓞 F))) (r : Fam ℝ)
    (ha : Ev (∀ a ∈ s, ∀ b ∈ s, a ∣ b))
    (hb : ∀ x : Fam (𝓞 F), Ev (x ∈ s) → Balanced x r) :
    ↑(#s) ≪[base] 1 := by
  classical
  by_cases hs : Ev s.Nonempty
  swap
  · exact price_zero ((ev_not.mpr hs).mono fun _ hi => by simpa using hi)
  obtain ⟨x,hx⟩ := ev_exists.mp hs
  choose! f hf using (show ∀ a b : 𝓞 F, a ∣ b → ∃ c, b = a*c from fun _ _ h => h)
  let t : Fam (Finset (𝓞 F)) := s.image (f x)
  have e : Ev (∀ y ∈ s, y = x * f x y) :=
    (ha.and hx).mono fun _ h y hy => hf _ _ (h.1 _ h.2 _ hy)
  refine Price.trans (.of_eq (y := ↑(#t)) (e.mono fun _ hi =>
    congrArg Nat.cast (card_image_iff.mpr ?_).symm)) ?_
  swap
  · refine (price_card_of_dense_bound t (Price.refl 1) ?_).congr_right (always (one_pow _))
    intro z hz
    obtain ⟨y,hy⟩ := ev_exists.mp (hz.mono fun _ hi => mem_image.mp hi)
    have bx := hb _ hx
    have by' := hb _ (ev_and.mp hy).1
    have he : Ev (‖im z‖ ≤ ‖(im x)⁻¹‖ * ‖im y‖) := by
      filter_upwards [e,hy,bx.ne] with i hi hy hn
      apply le_trans _ (norm_mul_le ..)
      apply le_of_eq
      congr 1
      rw [hi y hy.1,hy.2,map_mul]
      funext w
      exact (inv_mul_cancel_left₀ (im_ne hn w) _).symm
    price [he,always (norm_nonneg (im z)),bx.im_inv,by'.im_bound,comparable_coord z]
  · intro a ha b hb h
    exact (hi a ha).trans ((congrArg (x * ·) h).trans (hi b hb).symm)

theorem modest_balanced_divisors {x : Fam (𝓞 F)} (h : Ev (Rough x))
    (hm : ↑(Nm x) ≪[power ↑X] 1)
    (s : Fam (Finset (𝓞 F))) (r : Fam ℝ)
    (hs : Ev (∀ y ∈ s, y ∣ x))
    (hb : ∀ y : Fam (𝓞 F), Ev (y ∈ s) → Balanced y r) :
    ↑(#s) ≪[modest] 1 := by
  classical
  let f (y : 𝓞 F) := Ideal.span {y}
  let t : Fam (Finset (Ideal (𝓞 F))) := s.image f
  have ht := modest_divisors h hm t (hs.mono fun _ hi _ hj => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_span_singleton.mpr (hi y hy)))
  have he : Ev ((#s : ℝ) = ∑ j ∈ t, (#(s.filter fun y => f y = j) : ℝ)) :=
    always (by intro
               simpa using (sum_fiberwise_of_maps_to
                 (s := s) (fun _ hy => mem_image_of_mem f hy) (fun _ => (1:ℝ))).symm)
  refine Price.trans (.of_eq he) (Price.trans (.sum_card (x:=1) fun j _ => ?_) ?_)
  · exact (bounded_associates _ r (always (fun _ ha _ hb =>
      Ideal.span_singleton_le_span_singleton.mp
        (((mem_filter.mp hb).2.trans (mem_filter.mp ha).2.symm).le)))
      (fun y hy => hb y (hy.mono fun _ hi => (mem_filter.mp hi).1))).of_base
  · simpa

end

/-- Bounding multiplicative energy: few tuples with given product
if factors are rough and balanced. -/
theorem modest_tuples [IsTotallyComplex F] {ι : Type*} [Fintype ι]
    (s : Fam (Finset (ι → 𝓞 F))) (x : Fam (𝓞 F))
    (h : Ev (∀ a ∈ s, (∏ i, a i) = x ∧ ∀ i, Rough (a i)))
    (hb : ∀ a : Fam (ι → 𝓞 F), Ev (a ∈ s) → ∀ i, Balanced (a i) ↑X) :
    ↑(#s) ≪[modest] 1 := by
  classical
  by_cases hs : Ev s.Nonempty
  swap
  · exact price_zero ((ev_not.mpr hs).mono fun _ hi => by simpa using hi)
  obtain ⟨a,ha⟩ := ev_exists.mp hs
  have hx : Ev (Rough x) := (h.and ha).mono fun _ hi =>
    (hi.1 a hi.2).1 ▸ Rough.prod (fun i _ => (hi.1 a hi.2).2 i)
  have bx : Balanced x (↑X^Fintype.card ι) := by
    have e : Ev ((∏ i, a i) = x) := (h.and ha).mono fun _ hi => (hi.1 a hi.2).1
    simpa using (Balanced.prod (fun i _ => hb a ha i)).congr e
  have lx : ↑X ≪[power ↑X] 1 := by price [largeX]
  have hm := bx.norm_bound.of_base.trans ((lx.pow_bound _).pow_bound _)
  let t : Fam (ι → Finset (𝓞 F)) := fun i => s.image (· i)
  have hc : Ev ((#s:ℝ) ≤ ∏ i, (#(t i):ℝ)) := always (by
    intro
    rw [← Nat.cast_prod,← Fintype.card_piFinset,Nat.cast_le]
    exact card_le_card fun _ hy => Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hy)
  refine Price.trans (.of_le (always (Nat.cast_nonneg _)) hc) (.prod_bound fun i _ =>
    modest_balanced_divisors hx hm _ ↑X ?_ ?_)
  · filter_upwards [h] with j hj _ hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [← (hj b hb).1]
    exact dvd_prod_of_mem _ (mem_univ i)
  · intro y hy
    obtain ⟨b,hb'⟩ := ev_exists.mp (hy.mono fun _ hi => mem_image.mp hi)
    exact (hb _ (ev_and.mp hb').1 i).congr (ev_and.mp hb').2


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
