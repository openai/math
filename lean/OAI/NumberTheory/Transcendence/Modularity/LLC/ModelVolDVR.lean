module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelVol
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TFiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Local structure of the cyclotomic base

Finite flat over ℤ, and at each point a field or DVR; this remains true
when ℤ is replaced by a DVR with uniformizer a prime number. We give
a global function `Vol.unif` generating maximal ideals on the special fiber.

The proof uses infinitesimal uniqueness of the root of unity, once
the uniformizer is fixed, and flatness.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Vol

/-! ## Explicit parameter -/

section

variable {n m : ℕ} [NeZero n] {R S : Type*} [CommRing R] [CommRing S]
variable (q : Nat.Primes)

/-- The ramification index at q. -/
def ram (q : Nat.Primes) (n : ℕ) : ℕ :=
  (ordProj[(q : ℕ)] n).totient

/-- Explicit parameter at q. -/
def param (q : Nat.Primes) (z : Vol n R) : R :=
  if n.factorization q = 0 then (q : ℕ) else 1 - z.val ^ ordCompl[(q : ℕ)] n

omit [NeZero n] in
lemma ram_pos : 0 < ram q n := Nat.totient_pos.2 (pow_pos q.prop.pos _)

omit [NeZero n] in
lemma map_param (z : Vol n R) (f : R →+* S) :
    f (param q z) = param q (z.map f) := by
  unfold param
  split <;> simp

lemma associated_pow_param (z : Vol n R) :
    Associated ((param q z) ^ ram q n) (q : ℕ) := by
  unfold param
  split
  next h => simp [ram, h]
  next h => exact uniform_prime_power q.prop h (z.reduce (Nat.ordProj_dvd n q))

lemma param_dvd_q (z : Vol n R) : param q z ∣ (q : ℕ) :=
  (dvd_pow_self _ (ram_pos q).ne').trans (z.associated_pow_param q).dvd

lemma isUnit_param (z : Vol n R) : IsUnit (param q z) ↔ IsUnit ((q : ℕ) : R) := by
  rw [← (z.associated_pow_param q).isUnit_iff, isUnit_pow_iff (ram_pos q).ne']

omit [NeZero n] in
lemma param_dvd (z : Vol n R) :
    param q z ∣ 1 - z.val ^ ordCompl[(q : ℕ)] n := by
  unfold param
  split
  next h => simp [h, z.pow_order]
  next => rfl

lemma param_reduce (z : Vol n R) (h : m ∣ n) (eq : m.factorization q = n.factorization q) :
    param q (z.reduce h) = param q z := by
  unfold param
  rw [val_reduce, ← pow_mul, ← Nat.mul_div_assoc _ (Nat.ordProj_dvd ..),
    Nat.div_mul_cancel h, eq]

lemma param_smul (z : Vol n R) (a : (ZMod n)ˣ) :
    Associated (param q (a • z)) (param q z) := by
  unfold param
  split
  · rfl
  have hpos : NeZero (ordProj[(q : ℕ)] n) := ⟨pow_ne_zero _ q.prop.ne_zero⟩
  have h := ((univ n).reduce (Nat.ordProj_dvd n q)).prim
  replace h := (h.associated_sub_one_pow_sub_one_of_coprime <|
    (ZMod.val_coe_unit_coprime a).of_dvd_right (Nat.ordProj_dvd n q)).neg_neg.map z.lift
  rw [val_smul, ← pow_mul, mul_comm, pow_mul]
  simpa using h.symm

/-- Universal parameter at q. -/
def uniform (q : Nat.Primes) (n : ℕ) : Cyclo n := param q (univ n)

end

/-! ## Local algebra -/

section

variable {R A : Type} [CommRing R] [CommRing A]

private lemma roots_ext {I : Ideal A} (hI : I ^ 2 = ⊥) {d : ℕ} (hd : IsUnit (d : A))
    {x y : A} (hx : x ^ d = 1) (hy : y ^ d = 1)
    (he : Ideal.Quotient.mk I y = Ideal.Quotient.mk I x) : y = x := by
  have hs : (y - x) ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← hI]
    exact Ideal.pow_mem_pow ((Ideal.Quotient.eq).mp he) _
  have H (i : ℕ) : y ^ i * x = x ^ i * x + x ^ i * i * (y - x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ]
      linear_combination y * ih + x ^ i * (i : A) * hs
  apply sub_eq_zero.mp
  apply hd.mul_right_inj.mp
  specialize H d
  rw [hx, hy] at H
  simpa using H.symm

/-- Epimorphic generation by one element. -/
private def Gen (f : R →+* A) (x : A) : Prop :=
  ∀ {S : Type} [CommRing S] (g g' : A →+* S), g.comp f = g'.comp f → g x = g' x → g = g'

private lemma unram [Algebra R A] {x : A} (gen : Gen (algebraMap R A) x)
    {t : A} {d : ℕ} (hd : IsUnit (d : A)) (hx : t ∣ 1 - x ^ d) :
    Algebra.FormallyUnramified R (A ⧸ Ideal.span {t}) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI g g' he
  let π := Ideal.Quotient.mkₐ R (Ideal.span {t})
  have hpow : (π x) ^ d = 1 := by
    rw [eq_comm, ← sub_eq_zero, ← map_pow, ← map_one π, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  suffices h : (g.comp π).toRingHom = (g'.comp π).toRingHom by
    ext y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun h a
  apply gen
  · ext a; simp
  change g (π x) = g' (π x)
  exact roots_ext hI (by simpa using hd.map (g.comp π)) (by rw [← map_pow, hpow, map_one])
    (by rw [← map_pow, hpow, map_one]) (DFunLike.congr_fun he (π x))

variable [IsLocalRing R] [IsLocalRing A]

private lemma max_span (f : R →+* A) [IsLocalHom f] (ft : f.EssFiniteType)
    {x : A} (gen : Gen f x) {t : A} {d : ℕ} (hd : IsUnit (d : A))
    (hx : t ∣ 1 - x ^ d) (ht : t ∈ maximalIdeal A)
    (small : (maximalIdeal R).map f ≤ Ideal.span {t}) :
    maximalIdeal A = Ideal.span {t} := by
  let I := Ideal.span {t}
  let := f.toAlgebra
  have : Algebra.FormallyUnramified R (A ⧸ I) := unram gen hd hx
  have : Algebra.EssFiniteType R A := ft
  have : Algebra.EssFiniteType R (A ⧸ I) := .comp R A _
  have : IsLocalRing (A ⧸ I) := quotient_of_ne_top I (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal A).ne_top ((Ideal.span_singleton_le_iff_mem _).mpr ht))
  have : IsLocalHom (algebraMap R (A ⧸ I)) := by
    change IsLocalHom ((Ideal.Quotient.mk I).comp f)
    have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
    infer_instance
  symm
  apply eq_maximalIdeal
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient,
    isField_iff_maximalIdeal_eq, ← Algebra.FormallyUnramified.map_maximalIdeal (R := R)]
  change Ideal.map ((Ideal.Quotient.mk I).comp f) _ = ⊥
  rw [← Ideal.map_map, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact small

/-- Local Noetherian, maximal ideal generated by a regular element → DVR. -/
lemma dvr_of_span {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {t : B} (ht : t ∈ nonZeroDivisors B) (hm : maximalIdeal B = Ideal.span {t}) :
    ∃ _ : IsDomain B, IsDiscreteValuationRing B := by
  have : IsRegularLocalRing (B ⧸ Ideal.span {t}) := by
    rw [← hm]
    change IsRegularLocalRing (ResidueField B)
    infer_instance
  have : IsRegularLocalRing B := .of_quotient_singleton ht
  have : IsDomain B := IsRegularLocalRing.isDomain _
  have h : ¬ IsField B := by
    rw [isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.ne_zero ht
  exact ⟨this, ((IsDiscreteValuationRing.TFAE B h).out 1 5 rfl rfl).mpr ⟨⟨t, hm⟩⟩⟩

variable [IsDomain R] [CharZero R] {n : ℕ} [NeZero n]

omit [IsDomain R] in
private lemma generic (f : R →+* A) [IsLocalHom f] (ft : f.EssFiniteType)
    (z : Vol n A) (gen : Gen f z.val) (hm : maximalIdeal R = ⊥) :
    IsField A := by
  have hu : IsUnit (n : A) := by
    rw [← map_natCast f]
    apply IsUnit.map
    rw [← notMem_maximalIdeal, hm, Ideal.mem_bot]
    exact_mod_cast NeZero.ne n
  rw [isField_iff_maximalIdeal_eq,
    max_span (t := 0) f ft gen hu (by simp [z.pow_order]) (Ideal.zero_mem _) (by simp [hm])]
  simp

private lemma special [IsNoetherianRing A] {q : Nat.Primes}
    (f : R →+* A) [IsLocalHom f] (ft : f.EssFiniteType) (flat : f.Flat)
    (z : Vol n A) (gen : Gen f z.val) (hm : maximalIdeal R = Ideal.span {((q : ℕ) : R)}) :
    maximalIdeal A = Ideal.span {param q z} ∧ ∃ _ : IsDomain A, IsDiscreteValuationRing A := by
  have hq : ¬ IsUnit ((q : ℕ) : A) := by
    rw [← map_natCast f, isUnit_map_iff, ← notMem_maximalIdeal, hm, not_not]
    exact Ideal.mem_span_singleton_self _
  have ht : param q z ∈ maximalIdeal A := fun hu => hq ((z.isUnit_param q).mp hu)
  have hu : IsUnit ((ordCompl[(q : ℕ)] n : ℕ) : A) := by
    obtain ⟨a,b,he⟩ : IsCoprime ((q : ℕ) : A) (ordCompl[(q : ℕ)] n) := by
      simpa only [map_natCast] using (Nat.coprime_ordCompl q.prop (NeZero.ne n)).isCoprime.map (Int.castRingHom A)
    rcases isUnit_or_isUnit_of_add_one he with h|h
    · exact (hq (isUnit_of_mul_isUnit_right h)).elim
    · exact isUnit_of_mul_isUnit_right h
  have hmA : maximalIdeal A = Ideal.span {param q z} := by
    apply max_span f ft gen hu (param_dvd ..) ht
    rw [hm, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact param_dvd_q ..
  refine ⟨hmA, dvr_of_span ?_ hmA⟩
  have hq : ((q : ℕ) : A) ∈ nonZeroDivisors A := by
    let := f.toAlgebra
    have : Module.Flat R A := flat
    rw [← map_natCast (algebraMap R A), mem_nonZeroDivisors_iff_left]
    intro x hx
    have hr : ((q : ℕ) : R) ∈ nonZeroDivisors R := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      exact_mod_cast q.prop.ne_zero
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors hr (by simpa [Algebra.smul_def] using hx)
  obtain ⟨a,ha⟩ := z.param_dvd_q q
  rw [ha, mul_mem_nonZeroDivisors] at hq
  exact hq.1

end

/-! ## Points and powers -/

section

variable {R S : Type} [CommRing R] [CommRing S] {n m k : ℕ}

def pt (z : Vol n R) : (Sp (Cyclo n)).pt R := Sp.pt z.lift

def ofPt (x : (Sp (Cyclo n)).pt R) : Vol n R := (univ n).map x.toRingHom

@[simp] lemma ofPt_pt (z : Vol n R) : ofPt z.pt = z := by
  simp [ofPt, pt]

@[simp] lemma pt_ofPt (x : (Sp (Cyclo n)).pt R) : (ofPt x).pt = x := by
  simp [ofPt, pt]

@[simp] lemma ofPt_map (x : (Sp (Cyclo n)).pt R) (f : R →+* S) :
    ofPt (x.map f) = (ofPt x).map f := by
  simp [ofPt, map_map]

@[simp] lemma pt_map (z : Vol n R) (f : R →+* S) :
    z.pt.map f = (z.map f).pt := by
  simp [pt]

lemma ofPt_injective : Function.Injective (ofPt (n := n) (R := R)) :=
  Function.LeftInverse.injective pt_ofPt

variable [NeZero n] [NeZero m]

/-- Power morphism from reducing volume, then changing by a unit. -/
def power (h : m ∣ n) (a : (ZMod m)ˣ) : Sp (Cyclo n) ⟶ Sp (Cyclo m) :=
  (a • (univ n).reduce h).pt.hom

@[simp] lemma ofPt_power (h : m ∣ n) (a : (ZMod m)ˣ) (x : (Sp (Cyclo n)).pt R) :
    ofPt ((power h a).pt x) = a • (ofPt x).reduce h := by
  rw [power]
  conv_lhs => rw [← Sp.pt_toRingHom x, Scheme.pt.pt_hom, ofPt_map, ofPt_pt]
  rw [map_smul, map_reduce]
  rfl

@[simp] lemma power_pt (h : m ∣ n) (a : (ZMod m)ˣ) (z : Vol n R) :
    (power h a).pt z.pt = (a • z.reduce h).pt := by
  apply ofPt_injective
  rw [ofPt_power, ofPt_pt, ofPt_pt]

@[simp] lemma power_id : power (dvd_refl n) 1 = 𝟙 _ := by
  apply Scheme.Hom.ext_pt
  intro _ _ x
  apply ofPt_injective
  simp

@[reassoc] lemma power_comp [NeZero k] (h : m ∣ n) (a : (ZMod m)ˣ) (g : k ∣ m) (b : (ZMod k)ˣ) :
    power h a ≫ power g b = power (g.trans h) (b * ZMod.unitsMap g a) := by
  apply Scheme.Hom.ext_pt
  intro _ _ x
  apply ofPt_injective
  simp [reduce_smul, mul_smul]

end

/-! ## Structure after base change -/

variable {R : Type} [CommRing R] {n : ℕ}

private lemma local_structure [NeZero n] [IsNoetherianRing R] [IsDomain R] [CharZero R]
    {X : Scheme} (fst : X ⟶ Sp (Cyclo n)) (snd : X ⟶ Sp R)
    [IsFinite snd] [Flat snd]
    (ext : ∀ {S : Type} [CommRing S] (a b : X.pt S),
      fst.pt a = fst.pt b → snd.pt a = snd.pt b → a = b)
    (x : X) :
    ((snd x).asIdeal = ⊥ → IsField (X.Os x)) ∧
    ∀ q : Nat.Primes, (snd x).asIdeal = Ideal.span {((q : ℕ) : R)} →
      maximalIdeal (X.Os x) = Ideal.span {param q (ofPt (fst.pt (X.ptOs x)))} ∧
      ∃ _ : IsDomain (X.Os x), IsDiscreteValuationRing (X.Os x) := by
  let := ((Sp R).ptOs (snd x)).toRingHom.toAlgebra
  let P : Ideal R := (snd x).asIdeal
  have : P.IsPrime := (snd x).isPrime
  have : IsLocalization.AtPrime ((Sp R).Os (snd x)) P := Sp.isLocalization_ptOs _
  have : IsDomain ((Sp R).Os (snd x)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ P.primeCompl_le_nonZeroDivisors
  have : CharZero ((Sp R).Os (snd x)) :=
    charZero_of_injective_algebraMap (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)
  let z := ofPt (fst.pt (X.ptOs x))
  have gen : Gen (snd.mapOs x) z.val := by
    intro S _ g h he ho
    apply Scheme.ptOs_map_injective x
    apply ext
    · apply ofPt_injective
      simp
      exact Vol.ext ho
    · simp [Scheme.pt_ptOs, he]
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian snd
  have ft : (snd.mapOs x).EssFiniteType := LocallyOfFiniteType.stalkMap snd x
  have hm := IsLocalization.AtPrime.map_eq_maximalIdeal P ((Sp R).Os (snd x))
  constructor
  · intro hp
    apply generic (snd.mapOs x) ft z gen
    change P = _ at hp
    rw [← hm, hp, Ideal.map_bot]
  · intro q hp
    apply special (snd.mapOs x) ft (Flat.stalkMap snd x) z gen
    change P = _ at hp
    rw [← hm, hp, Ideal.map_span, Set.image_singleton, map_natCast]

instance : IsFinite (toZ (Sp (Cyclo n))) := by
  rw [Subsingleton.elim (toZ _) (Sp.map (algebraMap ℤ (Cyclo n)))]
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

instance : Flat (toZ (Sp (Cyclo n))) := by
  rw [Subsingleton.elim (toZ _) (Sp.map (algebraMap ℤ (Cyclo n)))]
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

instance [NeZero n] (x : Sp (Cyclo n)) : IsPrincipalIdealRing ((Sp (Cyclo n)).Os x) := by
  have h := local_structure (n := n) (𝟙 _) (toZ _) (fun _ _ he _ => by simpa using he) x
  rcases Ideal.isPrime_int_iff.mp (toZ _ x).isPrime with he|⟨q,hq,he⟩
  · exact (h.1 he).isPrincipalIdealRing
  obtain ⟨_, _, _⟩ := h.2 ⟨q,hq⟩ he
  infer_instance


/-! ## Global section -/

variable {X Y : Scheme.{0}}

def sectionVol (f : X ⟶ Sp (Cyclo n)) : Vol n Γ(X, ⊤) :=
  (univ n).map (f.appTop.hom.comp Sp.global.toRingHom)

set_option backward.isDefEq.respectTransparency false in
lemma germ_sectionVol (f : X ⟶ Sp (Cyclo n)) (x : X) :
    (sectionVol f).map (X.germOs ⊤ x trivial) = ofPt (f.pt (X.ptOs x)) := by
  apply Vol.ext
  simp only [sectionVol, ofPt, val_map, RingHom.comp_apply]
  rw [← Scheme.Hom.spCoord_apply, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply,
    Sp.raw_eq_germ, Scheme.Hom.mapOs_germOs]
  rfl

lemma map_sectionVol (f : X ⟶ Y) (g : Y ⟶ Sp (Cyclo n)) :
    (sectionVol g).map f.appTop.hom = sectionVol (f ≫ g) := by
  rw [sectionVol, sectionVol, Scheme.Hom.comp_appTop]
  rfl

lemma power_sectionVol [NeZero n] (f : X ⟶ Sp (Cyclo n))
    {m : ℕ} [NeZero m] (h : m ∣ n) (a : (ZMod m)ˣ) :
    sectionVol (f ≫ power h a) = a • (sectionVol f).reduce h := by
  apply Vol.ext
  apply X.germOs_ext
  intro x _
  rw [← val_map, germ_sectionVol, Scheme.pt.pt_comp, ofPt_power,
    ← val_map, map_smul, map_reduce, germ_sectionVol]

lemma associated_param_sectionVol [NeZero n] (q : Nat.Primes)
    {m : ℕ} [NeZero m] (h : m ∣ n) (a : (ZMod m)ˣ) (eq : m.factorization q = n.factorization q)
    (f : X ⟶ Sp (Cyclo n)) (g : Y ⟶ Sp (Cyclo m)) (k : X ⟶ Y)
    (he : k ≫ g = f ≫ power h a) :
    Associated (k.appTop.hom (param q (sectionVol g))) (param q (sectionVol f)) := by
  rw [map_param, map_sectionVol, he, power_sectionVol, ← param_reduce q _ h eq]
  exact param_smul ..

instance : IsFinite (Fiber.snd (Sp (Cyclo n)) R) :=
  Fiber.snd_property @IsFinite _ _ inferInstance

/-- Uniformizer section on the base change of the cyclotomic base. -/
def unif (q : Nat.Primes) (n : ℕ) (R : Type) [CommRing R] :
    Γ(Fiber (Sp (Cyclo n)) R, ⊤) :=
  param q (sectionVol (Fiber.fst _ _))

variable [NeZero n]

lemma unif_smul (q : Nat.Primes) {S : Type} [CommRing S] (b : S →+* R)
    {m : ℕ} [NeZero m] (h : m ∣ n) (a : (ZMod m)ˣ) (eq : m.factorization q = n.factorization q) :
    Associated ((Fiber.map (power h a) b).appTop.hom (unif q m S)) (unif q n R) :=
  associated_param_sectionVol q h a eq _ _ _ (Fiber.map_fst ..)

variable [IsNoetherianRing R] [IsDomain R] [CharZero R]

lemma fiber_generic (x : Fiber (Sp (Cyclo n)) R)
    (hx : (Fiber.snd _ _ x).asIdeal = ⊥) :
    IsField ((Fiber (Sp (Cyclo n)) R).Os x) :=
  (local_structure (Fiber.fst _ _) (Fiber.snd _ _) (fun _ _ => Fiber.pt_ext) x).1 hx

lemma fiber_special (x : Fiber (Sp (Cyclo n)) R)
    (q : Nat.Primes) (hx : (Fiber.snd _ _ x).asIdeal = Ideal.span {((q : ℕ) : R)}) :
    ∃ _ : IsDomain ((Fiber (Sp (Cyclo n)) R).Os x),
      IsDiscreteValuationRing ((Fiber (Sp (Cyclo n)) R).Os x) :=
  ((local_structure (Fiber.fst _ _) (Fiber.snd _ _) (fun _ _ => Fiber.pt_ext) x).2 q hx).2

lemma unif_maximal (x : Fiber (Sp (Cyclo n)) R)
    (q : Nat.Primes) (hx : (Fiber.snd _ _ x).asIdeal = Ideal.span {((q : ℕ) : R)}) :
    maximalIdeal ((Fiber (Sp (Cyclo n)) R).Os x) =
      Ideal.span {(Fiber (Sp (Cyclo n)) R).germOs ⊤ x trivial (unif q n R)} := by
  rw [unif, map_param, germ_sectionVol]
  exact ((local_structure (Fiber.fst _ _) (Fiber.snd _ _) (fun _ _ => Fiber.pt_ext) x).2 q hx).1

end OAI.NumberTheory.Transcendence.Modularity.LLC.Vol

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

lemma dvr_cases {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (y : Sp R) :
    y.asIdeal = ⊥ ∨ y.asIdeal = maximalIdeal R := by
  by_cases hy : y.asIdeal = ⊥
  · exact .inl hy
  · exact .inr (eq_maximalIdeal (y.isPrime.isMaximal hy))

set_option backward.isDefEq.respectTransparency false in
lemma os_flat {R : Type*} [CommRing R] {X : Scheme}
    (f : X ⟶ Sp R) [Flat f] (x : X) : (f.pt (X.ptOs x)).toRingHom.Flat := by
  rw [Scheme.pt_ptOs, Sp.toRingHom_map]
  refine RingHom.Flat.comp ?_ (Flat.stalkMap f x)
  let := ((Sp R).ptOs (f x)).toRingHom.toAlgebra
  let P : Ideal R := (f x).asIdeal
  have : IsLocalization P.primeCompl ((Sp R).Os (f x)) := Sp.isLocalization_ptOs _
  exact IsLocalization.flat _ P.primeCompl

lemma os_flat_int {X : Scheme} [Flat (toZ X)] (x : X) : Module.Flat ℤ (X.Os x) := by
  rw [← RingHom.flat_algebraMap_iff, Subsingleton.elim (algebraMap ℤ _)
    ((toZ X).pt (X.ptOs x)).toRingHom]
  exact os_flat ..

namespace Vol
variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false in
lemma os_dvd_int (x : Sp (Cyclo n)) {z : (Sp (Cyclo n)).Os x} (hz : z ≠ 0) :
    ∃ r : ℤ, r ≠ 0 ∧ z ∣ r := by
  let A := (Sp (Cyclo n)).Os x
  let P : Ideal (Cyclo n) := x.asIdeal
  let := ((Sp (Cyclo n)).ptOs x).toRingHom.toAlgebra
  have : IsLocalization P.primeCompl A := Sp.isLocalization_ptOs _
  let f := algebraMap (Cyclo n) A
  obtain ⟨b,hb⟩ := IsLocalization.surj P.primeCompl z
  have h : b.1 ≠ 0 := by
    intro he
    rw [he, map_zero] at hb
    exact mul_ne_zero hz (IsLocalization.map_units A b.2).ne_zero hb
  obtain ⟨r,hr,e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) b.1).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h)
  refine ⟨r,hr,dvd_trans (show z ∣ f b.1 from ⟨_, hb.symm⟩) ?_⟩
  have e' := map_dvd f e
  rw [Subsingleton.elim (algebraMap ℤ (Cyclo n)) (Int.castRingHom _),
    Int.coe_castRingHom, map_intCast] at e'
  exact e'

/-- Flatness over ℤ implies flatness over the cyclotomic base. -/
theorem flat {X : Scheme} [Flat (toZ X)] (f : X ⟶ Sp (Cyclo n)) : Flat f := by
  apply Flat.of_stalkMap
  intro x
  let := (f.mapOs x).toAlgebra
  have := os_flat_int x
  have : Module.IsTorsionFree ((Sp (Cyclo n)).Os (f x)) (X.Os x) := by
    constructor
    intro z hz a b he
    obtain ⟨r,hr,c,hc⟩ := os_dvd_int (f x) hz.ne_zero
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
    change z • a = z • b at he
    change r • a = r • b
    rw [← Int.cast_smul_eq_zsmul ((Sp (Cyclo n)).Os (f x)), ← Int.cast_smul_eq_zsmul
      ((Sp (Cyclo n)).Os (f x)) r b, hc, mul_comm, mul_smul, he, mul_smul]
  exact (inferInstance : Module.Flat ((Sp (Cyclo n)).Os (f x)) (X.Os x))

variable {m : ℕ} [NeZero m]

instance (h : m ∣ n) (a : (ZMod m)ˣ) : IsFinite (power h a) := by
  have : IsFinite (power h a ≫ toZ _) := by rw [comp_toZ]; infer_instance
  exact .of_comp _ (toZ _)

instance (h : m ∣ n) (a : (ZMod m)ˣ) : Flat (power h a) := flat _

theorem surjective_flat_proper {X Y : Scheme} [Nonempty X] [PreconnectedSpace Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f] [IsProper f] : Surjective f := by
  have h : IsClopen (Set.range f) :=
    ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (h.eq_univ (Set.range_nonempty _))⟩

instance : Surjective (toZ (Sp (Cyclo n))) := surjective_flat_proper _

instance (h : m ∣ n) (a : (ZMod m)ˣ) : Surjective (power h a) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (toZ (Sp (Cyclo m)))
  exact surjective_flat_proper _

end Vol
end OAI.NumberTheory.Transcendence.Modularity.LLC
