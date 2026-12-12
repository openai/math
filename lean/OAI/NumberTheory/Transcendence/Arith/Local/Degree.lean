module

public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Profinite powers and unramified degree

We define profinite powers, establish that the absolute Galois group
of a finite field is `ZHat`, and define the unramified degree on local
Galois groups. Our convention sends **arithmetic** Frobenius to 1,
hence geometric to −1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Filter
open scoped Topology

namespace ZHat

instance t2SpaceMul : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)

/-! ### Profinite powers -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_pow_fn :
    ∃ f : G × ZHat → G, Continuous f ∧ ∀ g (n : ℕ), f (g, n) = g ^ n := by
  let Q (H : OpenNormalSubgroup G) := G ⧸ H.toSubgroup
  let π (H : OpenNormalSubgroup G) : G →* Q H := QuotientGroup.mk' _
  let (H : OpenNormalSubgroup G) : Fintype (Q H) := Fintype.ofFinite _
  let s := {x : (G × ZHat) × G | ∀ H, π H x.2 =
    π H x.1.1 ^ (mod (Fintype.card (Q H)) x.1.2).val}
  have hc : IsClosed s := by
    unfold s
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun H => ?_
    have h : Continuous (π H) := QuotientGroup.continuous_mk
    have h' : Continuous (fun y : Q H × ZMod (Fintype.card (Q H)) => y.1 ^ y.2.val) :=
      continuous_of_discreteTopology
    exact isClosed_eq (h.comp continuous_snd)
      (h'.comp ((h.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_mod _).comp (continuous_snd.comp continuous_fst))))
  have hn (g : G) (n : ℕ) : ((g, (n : ZHat)), g ^ n) ∈ s := by
    intro H
    simp only [map_pow, map_natCast, ZMod.val_natCast, pow_mod_card]
  let p : s → G × ZHat := fun x => x.val.1
  have : CompactSpace s := isCompact_iff_compactSpace.mp hc.isCompact
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hb : Function.Bijective p := by
    constructor
    · intro x y he
      refine Subtype.ext (Prod.ext he ?_)
      change x.val.1 = y.val.1 at he
      by_contra h
      have h' : (1 : G) ∈ ({x.val.2⁻¹ * y.val.2} : Set G)ᶜ :=
        fun he => h (inv_mul_eq_one.mp (Eq.symm he))
      obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        isClosed_singleton.isOpen_compl h'
      have eq : π H x.val.2 = π H y.val.2 := by rw [x.prop H, y.prop H, he]
      exact hH (QuotientGroup.eq.mp eq) rfl
    · rintro ⟨g, z⟩
      change (g, z) ∈ Set.range p
      exact denseRange_natCast.induction_on z
        ((isCompact_range hp).isClosed.preimage (continuous_const.prodMk continuous_id))
        fun n => ⟨⟨_, hn g n⟩, rfl⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p hb) hp
  refine ⟨_, continuous_snd.comp (continuous_subtype_val.comp e.symm.continuous), ?_⟩
  exact fun g n => congrArg (fun x : s => x.val.2) (e.symm_apply_apply ⟨_, hn g n⟩)

/-- Power of an element of a profinite group by a profinite integer. -/
def pow (g : G) (z : ZHat) : G := exists_pow_fn.choose (g, z)

@[fun_prop]
theorem continuous_pow : Continuous (fun x : G × ZHat => pow x.1 x.2) :=
  exists_pow_fn.choose_spec.1

@[simp]
theorem pow_natCast (g : G) (n : ℕ) : pow g (n : ZHat) = g ^ n :=
  exists_pow_fn.choose_spec.2 g n

@[simp]
theorem pow_zero (g : G) : pow g 0 = 1 := by simpa using pow_natCast g 0

@[simp]
theorem pow_one (g : G) : pow g 1 = g := by simpa using pow_natCast g 1

theorem pow_add (g : G) : ∀ x y, pow g (x + y) = pow g x * pow g y := by
  refine denseRange_natCast.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a b
  rw [← Nat.cast_add, pow_natCast, pow_natCast, pow_natCast, _root_.pow_add]

@[simp]
theorem pow_neg (g : G) (x : ZHat) : pow g (-x) = (pow g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_add, neg_add_cancel, pow_zero])

@[simp]
theorem pow_intCast (g : G) (n : ℤ) : pow g (n : ZHat) = g ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
      rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [Int.cast_neg, Int.cast_natCast, pow_neg, pow_natCast]

theorem pow_mul (g : G) : ∀ x y, pow g (x * y) = pow (pow g x) y := by
  refine denseRange_natCast.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a b
  rw [← Nat.cast_mul, pow_natCast, pow_natCast, pow_natCast, _root_.pow_mul]

theorem mul_pow {g h : G} (hc : Commute g h) (x : ZHat) :
    pow (g * h) x = pow g x * pow h x := by
  refine denseRange_natCast.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro n
  simp [hc.mul_pow]

@[simp]
theorem one_pow (x : ZHat) : pow (1 : G) x = 1 := by
  refine denseRange_natCast.induction_on x (isClosed_eq (by fun_prop) continuous_const) ?_
  simp

@[simp]
theorem inv_pow (g : G) (x : ZHat) : pow g⁻¹ x = (pow g x)⁻¹ := by
  refine denseRange_natCast.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp

open Multiplicative

/-- The continuous homomorphism sending 1 to g. -/
def powHom (g : G) : Multiplicative ZHat →* G where
  toFun x := pow g x.toAdd
  map_one' := pow_zero g
  map_mul' _ _ := pow_add ..

theorem powHom_apply (g : G) (x : Multiplicative ZHat) : powHom g x = pow g x.toAdd := rfl

@[simp]
theorem powHom_ofAdd (g : G) (x : ZHat) : powHom g (ofAdd x) = pow g x := rfl

@[fun_prop]
theorem continuous_powHom (g : G) : Continuous (powHom g) :=
  continuous_pow.comp (continuous_const.prodMk continuous_toAdd)

theorem eq_powHom (f : Multiplicative ZHat →* G) (hc : Continuous f) :
    f = powHom (f (ofAdd 1)) := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := ofAdd.surjective x
  rw [powHom_ofAdd]
  refine denseRange_natCast.induction_on z
    (isClosed_eq (hc.comp continuous_ofAdd) (by fun_prop)) ?_
  intro n
  rw [pow_natCast, ← _root_.map_pow, ← ofAdd_nsmul]
  simp

theorem map_pow {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    (f : G →* H) (hc : Continuous f) (g : G) (x : ZHat) :
    f (pow g x) = pow (f g) x := by
  refine denseRange_natCast.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  simp

theorem pow_mem_of_closed {S : Subgroup G} (hS : IsClosed (S : Set G)) {g : G}
    (hg : g ∈ S) (x : ZHat) : pow g x ∈ S := by
  refine denseRange_natCast.induction_on x (hS.preimage (by fun_prop)) ?_
  intro n; rw [pow_natCast]; exact S.pow_mem hg _

theorem range_powHom (g : G) :
    (powHom g).range = (Subgroup.zpowers g).topologicalClosure := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact pow_mem_of_closed (Subgroup.isClosed_topologicalClosure _)
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)) _
  · exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ⟨ofAdd 1, pow_one g⟩)
      (isCompact_range (continuous_powHom g)).isClosed

theorem pow_mod_coset {S : Subgroup G} (hS : IsClosed (S : Set G))
    {g : G} {n : ℕ} [NeZero n] (hg : g ^ n ∈ S) (x : ZHat) :
    (g ^ (mod n x).val)⁻¹ * pow g x ∈ S := by
  obtain ⟨z, hz⟩ := dvd_sub_mod_val n x
  rw [← pow_natCast, ← pow_neg, ← pow_add, neg_add_eq_sub, hz, pow_mul, pow_natCast]
  exact pow_mem_of_closed hS hg _

theorem pow_smul_mod {X : Type*} [MulAction G X] {t : X}
    (ht : IsClosed {g : G | g • t = t}) {g : G} {n : ℕ} [NeZero n]
    (hn : g ^ n • t = t) (x : ZHat) :
    pow g x • t = g ^ (mod n x).val • t := by
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact pow_mod_coset (S := MulAction.stabilizer G t) ht hn x

theorem pow_mod {g : G} {n : ℕ} [NeZero n] (hn : g ^ n = 1) (x : ZHat) :
    pow g x = g ^ (mod n x).val :=
  (inv_mul_eq_one.mp (pow_mod_coset (S := ⊥) (by simp) hn x)).symm

end ZHat

namespace Arith.Local

open IntermediateField Multiplicative

/-! ### Finite fields -/

namespace FiniteFrob

variable (k L : Type*) [Field k] [Finite k] [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L]

/-- Arithmetic Frobenius. -/
def arith : Gal(L/k) :=
  letI := Fintype.ofFinite k
  FiniteField.frobeniusAlgEquivOfAlgebraic k L

theorem arith_pow_apply (n : ℕ) (x : L) :
    (arith k L ^ n) x = x ^ (Nat.card k) ^ n := by
  let := Fintype.ofFinite k
  rw [arith, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    Nat.card_eq_fintype_card]

theorem arith_apply (x : L) : arith k L x = x ^ Nat.card k := by
  simpa using arith_pow_apply k L 1 x

variable [IsAlgClosed L]

local instance galois : IsGalois k L :=
  letI : IsAlgClosure k L := ⟨inferInstance, inferInstance⟩
  ⟨⟩

private theorem arithPow_surjective :
    Function.Surjective (ZHat.powHom (arith k L)) := by
  let H := (ZHat.powHom (arith k L)).range
  have hc : IsClosed (H : Set Gal(L/k)) :=
    (isCompact_range (ZHat.continuous_powHom _)).isClosed
  have hfix : fixedField H = ⊥ := by
    refine bot_unique fun x hx => IntermediateField.mem_bot.mpr
      ((pow_card_eq_iff ..).mp ?_)
    rw [← arith_apply]
    exact (mem_fixedField_iff ..).mp hx _ ⟨ofAdd 1, ZHat.pow_one _⟩
  have h := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
  change (fixedField H).fixingSubgroup = H at h
  rw [hfix, fixingSubgroup_bot] at h
  intro g
  change g ∈ H
  rw [← h]
  trivial

private theorem pow_apply (z : ZHat) (x : L) (n : ℕ) [NeZero n]
    (hx : x ^ (Nat.card k) ^ n = x) :
    ZHat.pow (arith k L) z x = x ^ (Nat.card k) ^ (ZHat.mod n z).val := by
  have hc : IsClosed {g : Gal(L/k) | g • x = x} := by
    refine isClosed_iff_frequently.mpr fun g hg => ?_
    obtain ⟨_, hh, he⟩ := (hg.and_eventually
      (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g)).exists
    exact he.symm.trans hh
  rw [← arith_pow_apply] at hx ⊢
  exact ZHat.pow_smul_mod hc hx z

private theorem arithPow_ker (z : ZHat) (hz : ZHat.pow (arith k L) z = 1) :
    z = 0 := by
  let q := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  have hq' : (q : L) = 0 := by
    let := Fintype.ofFinite k
    rw [← map_natCast (algebraMap k L), show q = Fintype.card k from Nat.card_eq_fintype_card,
      FiniteField.cast_card_eq_zero, map_zero]
  refine ZHat.eq_of_mod fun n _ => ?_
  have hn := NeZero.ne n
  have hqn : 1 < q ^ n := one_lt_pow₀ hq hn
  let N := q ^ n - 1
  have : NeZero N := ⟨(Nat.sub_pos_of_lt hqn).ne'⟩
  have : NeZero (N : L) := ⟨by
    rw [Nat.cast_sub hqn.le, Nat.cast_pow, hq', zero_pow hn, Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L N
  have hx' : x ^ q ^ n = x := by
    rw [show q ^ n = N + 1 from (Nat.sub_add_cancel hqn.le).symm, pow_succ, hx.pow_eq_one, one_mul]
  let r := (ZHat.mod n z).val
  have he : x ^ q ^ r = x := by
    simpa only [hz, AlgEquiv.one_apply] using (pow_apply k L z x n hx').symm
  rw [map_zero]
  apply ZMod.val_injective
  rw [ZMod.val_zero]
  by_contra hr
  have hqr : 1 < q ^ r := one_lt_pow₀ hq hr
  have hd : N ∣ q ^ r - 1 :=
    hx.dvd_of_pow_eq_one _ (by
      have h0 := hx.ne_zero (NeZero.ne N)
      rw [pow_sub₀ x h0 hqr.le, he, pow_one, mul_inv_cancel₀ h0])
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hqr) hd
  have hlt : q ^ r < q ^ n := pow_lt_pow_right₀ hq (ZMod.val_lt _)
  omega

theorem bijective : Function.Bijective (ZHat.powHom (arith k L)) :=
  ⟨(injective_iff_map_eq_one _).mpr (fun x => arithPow_ker k L x.toAdd), arithPow_surjective k L⟩

/-- The continuous isomorphism sending 1 to arithmetic Frobenius. -/
def equiv : Multiplicative ZHat ≃ₜ* Gal(L/k) :=
  let e := MulEquiv.ofBijective _ (bijective k L)
  let h := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (ZHat.continuous_powHom _)
  ⟨e, h.continuous, h.symm.continuous⟩

theorem equiv_ofAdd (z : ZHat) : equiv k L (ofAdd z) = ZHat.pow (arith k L) z := rfl

@[simp] theorem equiv_ofAdd_one : equiv k L (ofAdd 1) = arith k L := ZHat.pow_one _

theorem equiv_apply (z : Multiplicative ZHat) (x : L) (n : ℕ) [NeZero n]
    (hx : x ^ (Nat.card k) ^ n = x) :
    equiv k L z x = x ^ (Nat.card k) ^ (ZHat.mod n z.toAdd).val :=
  pow_apply k L z.toAdd x n hx

theorem apply_eq (g : Gal(L/k)) (x : L) (n : ℕ) [NeZero n]
    (hx : x ^ (Nat.card k) ^ n = x) :
    g x = x ^ (Nat.card k) ^ (ZHat.mod n ((equiv k L).symm g).toAdd).val := by
  simpa using equiv_apply k L ((equiv k L).symm g) x n hx

end FiniteFrob

/-! ### Absolute degree -/

variable (p : ℕ) [Fact p.Prime]

/-- Degree on the absolute Galois group of ℚ_p. -/
def absDegree : GQp p →* Multiplicative ZHat :=
  (FiniteFrob.equiv (res ℚ_[p]) _).symm.toMulEquiv.toMonoidHom.comp (residueAction p)

@[fun_prop]
theorem continuous_absDegree : Continuous (absDegree p) :=
  (FiniteFrob.equiv _ _).symm.continuous.comp (continuous_residueAction p)

theorem equiv_absDegree (g : GQp p) :
    FiniteFrob.equiv (res ℚ_[p]) _ (absDegree p g) = residueAction p g :=
  ContinuousMulEquiv.apply_symm_apply ..

theorem absDegree_surjective : Function.Surjective (absDegree p) := by
  intro x
  obtain ⟨g, hg⟩ := residueAction_surjective p (FiniteFrob.equiv _ _ x)
  exact ⟨g, (FiniteFrob.equiv _ _).injective ((equiv_absDegree p g).trans hg)⟩

theorem ker_absDegree : (absDegree p).ker = inertia p := by
  ext g
  rw [← ker_residueAction, MonoidHom.mem_ker, MonoidHom.mem_ker, ← equiv_absDegree,
    map_eq_one_iff _ (FiniteFrob.equiv _ _).injective]

variable {p}

theorem isGeoFrob_pow_iff {g : GQp p} (n : ℕ) :
    IsGeoFrob g (p ^ n) ↔ absDegree p g = ofAdd (-(n : ZHat)) := by
  rw [isGeoFrob_iff_res]
  let e := FiniteFrob.equiv (res ℚ_[p]) (res (Qpbar p))
  have h : e (ofAdd (-(n : ZHat))) = (FiniteFrob.arith _ _ ^ n)⁻¹ := by
    rw [FiniteFrob.equiv_ofAdd, ZHat.pow_neg, ZHat.pow_natCast]
  rw [← e.injective.eq_iff, h, equiv_absDegree, ← mul_eq_one_iff_eq_inv', AlgEquiv.ext_iff]
  simp only [AlgEquiv.mul_apply, FiniteFrob.arith_pow_apply, residueAction_apply,
    card_res_qp, AlgEquiv.one_apply]

theorem isGeoFrob_abs_iff {g : GQp p} :
    IsGeoFrob g p ↔ absDegree p g = ofAdd (-1) := by
  simpa using isGeoFrob_pow_iff (g := g) 1

/-! ### Normalization on the local Galois group -/

variable (K : IntermediateField ℚ ℂ) [NumberField K]
  (ι : qbar →+* Qpbar p)

theorem absDegree_eq_one {g : GQp p} : absDegree p g = 1 ↔ g ∈ inertia p := by
  rw [← ker_absDegree, MonoidHom.mem_ker]

theorem isGeoFrob_iff_absDegree (g : GQp p) :
    IsGeoFrob g (resCard K ι) ↔ absDegree p g = ofAdd (-1) ^ resDeg K ι := by
  rw [resCard_eq_pow, isGeoFrob_pow_iff, ← ofAdd_nsmul]
  simp

theorem exists_degree (x : localGal K ι) :
    ∃ z, z ^ resDeg K ι = absDegree p x := by
  let H := (powMonoidHom (α := Multiplicative ZHat) (resDeg K ι)).range
  change (x : GQp p) ∈ H.comap (absDegree p)
  obtain ⟨g, hg⟩ := exists_geoFrobAt K ι
  refine hg.localGal_le _ ?_ ?_ ?_ x.prop
  · have hc : IsClosed (H : Set (Multiplicative ZHat)) :=
      (isCompact_range (f := fun x : Multiplicative ZHat => x ^ resDeg K ι) (by fun_prop)).isClosed
    exact hc.preimage (continuous_absDegree p)
  · intro y hy
    rw [Subgroup.mem_comap, absDegree_eq_one.mpr hy.1]
    exact one_mem _
  · exact ⟨_, ((isGeoFrob_iff_absDegree ..).mp hg.2).symm⟩

/-- Unramified degree on the local Galois group. -/
def localDegree : localGal K ι →* Multiplicative ZHat where
  toFun x := (exists_degree K ι x).choose
  map_one' := by
    rw [← pow_left_inj (resDeg_pos K ι).ne', (exists_degree K ι 1).choose_spec]
    simp
  map_mul' x y := by
    rw [← pow_left_inj (resDeg_pos K ι).ne', mul_pow, (exists_degree K ι _).choose_spec,
      (exists_degree K ι x).choose_spec, (exists_degree K ι y).choose_spec]
    exact map_mul _ _ _

theorem localDegree_pow (x : localGal K ι) :
    localDegree K ι x ^ resDeg K ι = absDegree p x :=
  (exists_degree K ι x).choose_spec

@[fun_prop]
theorem continuous_localDegree : Continuous (localDegree K ι) := by
  have h : Continuous (fun x : Multiplicative ZHat => x ^ resDeg K ι) := by fun_prop
  rw [(h.isClosedEmbedding (IsMulTorsionFree.pow_left_injective
    (resDeg_pos K ι).ne')).isInducing.continuous_iff]
  simp only [Function.comp_def, localDegree_pow]
  exact (continuous_absDegree p).comp continuous_subtype_val

theorem localDegree_eq_one {x : localGal K ι} :
    localDegree K ι x = 1 ↔ (x : GQp p) ∈ inertia p := by
  rw [← pow_left_inj (resDeg_pos K ι).ne', localDegree_pow, one_pow, absDegree_eq_one]

theorem ker_localDegree : (localDegree K ι).ker = (inertia p).subgroupOf (localGal K ι) :=
  SetLike.ext fun _ => localDegree_eq_one K ι

theorem isGeoFrob_local_iff (x : localGal K ι) :
    IsGeoFrob (x : GQp p) (resCard K ι) ↔ localDegree K ι x = ofAdd (-1) := by
  rw [isGeoFrob_iff_absDegree, ← localDegree_pow, pow_left_inj (resDeg_pos K ι).ne']

variable {K ι} in
theorem IsGeoFrob.localDegree_inv {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    localDegree K ι g⁻¹ = ofAdd 1 := by
  rw [map_inv, (isGeoFrob_local_iff ..).mp hg, ofAdd_neg, inv_inv]

variable {K ι} in
theorem IsGeoFrob.localDegree_pow {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) (z : ZHat) :
    localDegree K ι (ZHat.pow g⁻¹ z) = ofAdd z := by
  refine ZHat.denseRange_natCast.induction_on z (isClosed_eq (by fun_prop) continuous_ofAdd) ?_
  intro n
  rw [ZHat.pow_natCast, map_pow, hg.localDegree_inv, ← ofAdd_nsmul]
  simp

theorem localDegree_surjective : Function.Surjective (localDegree K ι) := by
  obtain ⟨g, hg⟩ := exists_geoFrobAt K ι
  exact fun z => ⟨_, IsGeoFrob.localDegree_pow (g := ⟨g, hg.1⟩) hg.2 z.toAdd⟩

variable (n : ℕ) [NeZero n]

/-- Unramified degree modulo n. -/
def localDegreeMod : localGal K ι →* Multiplicative (ZMod n) where
  toFun g := ofAdd (ZHat.mod n (localDegree K ι g).toAdd)
  map_one' := by simp
  map_mul' _ _ := by simp

@[fun_prop]
theorem continuous_localDegreeMod : Continuous (localDegreeMod K ι n) :=
  continuous_ofAdd.comp ((ZHat.continuous_mod n).comp
    (continuous_toAdd.comp (continuous_localDegree K ι)))

theorem localDegreeMod_surjective :
    Function.Surjective (localDegreeMod K ι n) := by
  intro z
  obtain ⟨x, hx⟩ := ZHat.surjective_mod n z.toAdd
  obtain ⟨g, hg⟩ := localDegree_surjective K ι (ofAdd x)
  exact ⟨g, by change ofAdd _ = z; rw [hg, toAdd_ofAdd, hx, ofAdd_toAdd]⟩

theorem localDegreeMod_inertia (g : localGal K ι) (hg : (g : GQp p) ∈ inertia p) :
    localDegreeMod K ι n g = 1 := by
  change ofAdd _ = 1
  simp [(localDegree_eq_one ..).mpr hg]

variable {K ι}

theorem IsGeoFrob.localDegreeMod_inv {g : localGal K ι}
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    localDegreeMod K ι n g⁻¹ = ofAdd 1 := by
  change ofAdd _ = _
  rw [hg.localDegree_inv, toAdd_ofAdd, map_one]

theorem localDegree_inclusion {L : IntermediateField ℚ ℂ} [NumberField L]
    (h : K ≤ L) (g : localGal L ι) :
    localDegree K ι (Subgroup.inclusion (localGal_antitone ι h) g) =
      localDegree L ι g ^ (resDeg L ι / resDeg K ι) := by
  rw [← pow_left_inj (resDeg_pos K ι).ne', localDegree_pow,
    ← pow_mul, Nat.div_mul_cancel (resDeg_dvd ι h), localDegree_pow]
  rfl

/-! ### Unramified homomorphisms -/

variable (K ι)

theorem exists_unramified_hom {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (x : G) :
    ∃ f : localGal K ι →* G, Continuous f ∧
      (∀ g : localGal K ι, (g : GQp p) ∈ inertia p → f g = 1) ∧
      ∀ g : localGal K ι, IsGeoFrob (g : GQp p) (resCard K ι) → f g⁻¹ = x := by
  refine ⟨(ZHat.powHom x).comp (localDegree K ι),
    (ZHat.continuous_powHom _).comp (continuous_localDegree K ι), ?_, ?_⟩
  · intro g hg; rw [MonoidHom.comp_apply, (localDegree_eq_one ..).mpr hg, map_one]
  · intro g hg; rw [MonoidHom.comp_apply, hg.localDegree_inv, ZHat.powHom_ofAdd, ZHat.pow_one]

variable {K ι}

theorem localGal_hom_ext {G : Type*} [Monoid G] [TopologicalSpace G] [T2Space G]
    {f f' : localGal K ι →* G} (hf : Continuous f) (hf' : Continuous f')
    (hi : ∀ g : localGal K ι, (g : GQp p) ∈ inertia p → f g = f' g)
    {g : localGal K ι} (hg : IsGeoFrob (g : GQp p) (resCard K ι)) (he : f g = f' g) :
    f = f' := by
  refine MonoidHom.ext fun x =>
    closure_minimal ?_ (isClosed_eq hf hf') (dense_localGal hg x)
  rintro _ ⟨m, y, hy, rfl⟩
  change f _ = f' _
  rw [map_mul, map_pow, map_mul, map_pow, he, hi y hy]

end Arith.Local
end OAI.NumberTheory.Transcendence
