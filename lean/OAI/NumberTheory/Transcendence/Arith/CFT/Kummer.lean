module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.Adele.Ray
import OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Kummer tests

The characters of GK furnished by nth roots, assuming μ_n is already
in K. We give the elementary unramifiedness test (also stated for
individual roots, not assuming that containment). From reciprocity,
nth powers are detected by their images at finite places, since the
associated Kummer character otherwise matches the trivial Hecke character.

Then we prove an enlargement lemma: finite sets of primes S can be
chosen so the S-units mod n embed in the S-local multiplicative groups
mod n. Here S denotes rational primes and we use all places above.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Kummer

open Local Place Filter Topology


variable {K : IntermediateField ℚ ℂ} [NumberField K] {p n : ℕ}
  [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-! ## Local inertia -/

def localMap (K : IntermediateField ℚ ℂ) [NumberField K] (ι : qbar →+* Qpbar p) :
    (fin (finPlace K ι)).Completion →+* Qpbar p :=
  (localField K ι).val.toRingHom.comp (Local.completionEquiv K ι).toAlgHom.toRingHom

lemma fix_localMap (x : (fin (finPlace K ι)).Completion) {g : GQp p}
    (hg : g ∈ localGal K ι) : g (localMap K ι x) = localMap K ι x :=
  (mem_localField K ι).mp (Local.completionEquiv K ι x).property g hg

lemma norm_localMap (x : (fin (finPlace K ι)).Completion) :
    ‖localMap K ι x‖ = ‖x‖ :=
  norm_completionEquiv K ι x

lemma localMap_algebra (x : K) :
    localMap K ι (algebraMap K _ x) = ι (inclQbar K x) :=
  congrArg Subtype.val (Local.completionEquiv_apply K ι x)

lemma inertia_fix_of_unit (hn : ¬p ∣ n) {g : GQp p} (hg : g ∈ inertia p)
    {x : Qpbar p} (hx : ‖x ^ n‖ = 1) (he : g (x^n) = x^n) : g x = x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hx' : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn0).mp
    (by rwa [← norm_pow])
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx']; exact zero_lt_one)
  apply (div_eq_one_iff_eq hx0).mp
  apply eq_of_pow_eq_one hn _ (one_pow n)
  · rw [div_sub_one hx0, norm_div, hx', div_one]
    exact mem_inertia_iff_norm.mp hg x hx'.le
  · rw [div_pow, ← map_pow, he, div_self (pow_ne_zero n hx0)]

lemma inertia_fix (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    {x : qbar} (hx : x^n = inclQbar K t) {g : GQp p} (hg : g ∈ localInertia K ι) :
    resQ ι g x = x := by
  let v := finPlace K ι
  obtain ⟨m,hm⟩ := ht
  obtain ⟨y,hy⟩ := v.ord_surjective m
  let z := (fin v).algebraUnits t / y^n
  have hz : ‖z.val‖ = 1 := by
    rw [← v.ord_eq_zero_iff]
    unfold z
    rw [v.ord_div, v.ord_pow, hy]
    exact sub_eq_zero.mpr hm
  have he : (ι x / localMap K ι y)^n = localMap K ι z := by
    unfold z
    rw [div_pow, ← map_pow, hx, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      coe_algebraUnits, map_div₀, map_pow, localMap_algebra]
  have h : g (ι x / localMap K ι y) = ι x / localMap K ι y := by
    apply inertia_fix_of_unit hn hg.1
    · rw [he, norm_localMap]; exact hz
    · rw [he]
      exact fix_localMap ι _ hg.2
  rw [map_div₀, fix_localMap ι _ hg.2] at h
  apply ι.injective
  rw [resQ_apply]
  exact (div_left_inj' ((map_ne_zero (localMap K ι)).mpr y.ne_zero)).mp h

/-! ## Kummer symbol -/

variable [NeZero n]

lemma fixed_pow_one {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {y : A} (hy : y^n = 1) : g y = y := by
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
  rw [map_pow, hg]

lemma ratio_eq {A : Type*} [Field A] {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (g : A →+* A) (hg : g ζ = ζ) {x y : A} (hy : y ≠ 0) (he : x^n = y^n) :
    g x / x = g y / y := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact pow_ne_zero n hy (he.symm.trans (zero_pow (NeZero.ne n)))
  have h : g (x / y) = x / y :=
    fixed_pow_one hζ g hg (by rw [div_pow, he, div_self (pow_ne_zero n hy)])
  rw [map_div₀, div_eq_div_iff ((map_ne_zero g).mpr hy) hy] at h
  rw [div_eq_div_iff hx hy, h, mul_comm]

def root (n : ℕ) [NeZero n] (t : Kˣ) : qbar :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose

lemma root_pow (t : Kˣ) : root n t ^ n = inclQbar K t :=
  (IsAlgClosed.exists_pow_nat_eq (inclQbar K t) (Nat.pos_of_neZero n)).choose_spec

variable {ζ : K} (hζ : IsPrimitiveRoot ζ n)

lemma root_ne (t : Kˣ) : root n t ≠ 0 := by
  intro h
  exact ((map_ne_zero (inclQbar K)).mpr t.ne_zero) (by rw [← root_pow (n := n), h, zero_pow (NeZero.ne n)])

def value (n : ℕ) [NeZero n] (t : Kˣ) (g : GK K) : qbar :=
  g.val (root n t) / root n t

include hζ in
lemma value_eq {t : Kˣ} (g : GK K) {x : qbar} (hx : x^n = inclQbar K t) :
    value n t g = g.val x / x :=
  (ratio_eq (hζ.map_of_injective (inclQbar K).injective)
    g.val.toRingEquiv.toRingHom (apply_inclQbar K g ζ)
    (root_ne t) (hx.trans (root_pow t).symm)).symm

def homValue (hζ : IsPrimitiveRoot ζ n) (t : Kˣ) : GK K →* qbar where
  toFun := value n t
  map_one' := div_self (root_ne t)
  map_mul' g h := by
    have : (h.val (root n t))^n = inclQbar K t := by
      rw [← map_pow, root_pow, apply_inclQbar]
    rw [value_eq hζ g this]
    unfold value
    rw [← mul_div_assoc, div_mul_cancel₀ _ ((map_ne_zero h.val).mpr (root_ne t))]
    rfl

def symbol (hζ : IsPrimitiveRoot ζ n) : Kˣ →* GalChar K where
  toFun t :=
    { toMonoidHom := homValue hζ t
      isOpen_ker := by
        apply (homValue hζ t).ker.isOpen_of_mem_nhds (g := 1)
        have h := (continuous_subtype_val.tendsto (1 : GK K)).eventually
          (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (root n t)) _)
        exact mem_of_superset h (fun _ he => (div_eq_one_iff_eq (root_ne t)).mpr he) }
  map_one' := Char.ext fun g => by
    change value n 1 g = 1
    rw [value_eq hζ g (x := 1) (by simp), map_one, div_one]
  map_mul' a b := Char.ext fun g => by
    change value n (a*b) g = value n a g * value n b g
    rw [value_eq hζ g (x := root n a * root n b) (by simp [mul_pow, root_pow]),
      map_mul, mul_div_mul_comm]
    rfl

lemma symbol_apply (t : Kˣ) (g : GK K) :
    symbol hζ t g = g.val (root n t) / root n t := rfl

lemma symbol_apply_of_pow (t : Kˣ) (g : GK K) {x : qbar} (hx : x^n = inclQbar K t) :
    symbol hζ t g = g.val x / x :=
  value_eq hζ g hx

lemma symbol_pow (t : Kˣ) : symbol hζ t ^ n = 1 := by
  apply Char.ext
  intro g
  rw [Char.pow_apply, Char.one_apply, symbol_apply, div_pow, ← map_pow, root_pow,
    apply_inclQbar, div_self ((map_ne_zero _).mpr t.ne_zero)]

lemma symbol_eq_one (t : Kˣ) :
    symbol hζ t = 1 ↔ ∃ y, y^n = t := by
  constructor
  · intro h
    have hx : (root n t : ℂ) ∈ K := by
      rw [← forall_GK_apply_eq_iff]
      intro g hg
      apply (div_eq_one_iff_eq (root_ne t)).mp
      change symbol hζ t ⟨g,hg⟩ = 1
      rw [h, Char.one_apply]
    let y : K := ⟨_,hx⟩
    have hy : y ≠ 0 := by
      intro he
      exact root_ne t (show inclQbar K y = 0 from by rw [he, map_zero])
    refine ⟨Units.mk0 y hy, Units.ext ((inclQbar K).injective ?_)⟩
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact root_pow t
  · rintro ⟨y,rfl⟩
    rw [map_pow, symbol_pow]

lemma symbol_inertia (hn : ¬p ∣ n) (t : Kˣ)
    (ht : (n : ℤ) ∣ (finPlace K ι).ord ((fin (finPlace K ι)).algebraUnits t))
    (g : localGal K ι) (hg : g.val ∈ inertia p) :
    symbol hζ t (resK K ι g) = 1 := by
  rw [symbol_apply]
  exact (div_eq_one_iff_eq (root_ne t)).mpr
    (inertia_fix ι hn t ht (root_pow t) ⟨hg,g.property⟩)

lemma symbol_local (t : Kˣ) (g : localGal K ι)
    (ht : ∃ y, y ^ n = (fin (finPlace K ι)).algebraUnits t) :
    symbol hζ t (resK K ι g) = 1 := by
  obtain ⟨y,hy⟩ := ht
  let v := fin (finPlace K ι)
  have hζ' := (hζ.map_of_injective (algebraMap K v.Completion).injective).map_of_injective
    (localMap K ι).injective
  have he : (ι (root n t)) ^ n = (localMap K ι y)^n := by
    rw [← map_pow, root_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hy,
      coe_algebraUnits, localMap_algebra]
  have hne := (map_ne_zero (localMap K ι)).mpr y.ne_zero
  rw [symbol_apply]
  apply ι.injective
  rw [map_div₀, coe_resK, resQ_apply, map_one]
  have h := ratio_eq hζ' g.val.toRingEquiv.toRingHom
    (fix_localMap ι _ g.property) hne he
  calc
    _ = g.val (localMap K ι y) / localMap K ι y := h
    _ = 1 := by rw [fix_localMap ι _ g.property, div_self hne]

variable [Reciprocity]

lemma symbol_unramified (t : Kˣ) (v : FinPlace K)
    (hn : ¬v.resPrime.val ∣ n)
    (ht : (n : ℤ) ∣ v.ord ((fin v).algebraUnits t)) :
    (GalChar.hecke (symbol hζ t)).Unramified v := by
  obtain ⟨ι,hι⟩ := exists_finPlace K v
  rw [← hι, Match.unramified_iff ι (GalChar.match_hecke (symbol hζ t))]
  exact symbol_inertia ι hζ hn t (by rw [hι]; exact ht)

include hζ in
lemma pow_of_local (t : Kˣ)
    (ht : ∀ v : FinPlace K, ∃ y, y ^ n = (fin v).algebraUnits t) : ∃ y, y^n = t := by
  have h : Match (symbol hζ t) 1 := by
    apply Eventually.of_forall
    intro p ι g hg x hx
    obtain ⟨a,_,ha⟩ := (isGeoFrobK_iff K ι).mp hg
    have he : resK K ι a⁻¹ = g := by rw [map_inv, ha, inv_inv]
    rw [← he, symbol_local ι hζ _ _ (ht _)]
    rfl
  exact (symbol_eq_one hζ t).mp (h.unique_left Match.one)

/-! ## S-unit detection -/

variable {s : Set Nat.Primes}

omit [Reciprocity] in
lemma unit_pow {a : SUnits K s} :
    (∃ y, y^n = a) ↔ ∃ y, y^n = (a : Kˣ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩
  · rintro ⟨y,hy⟩
    refine ⟨⟨y, mem_SUnits.mpr (fun v hv => ?_)⟩,Subtype.ext hy⟩
    apply (pow_left_strictMonoOn₀ (NeZero.ne n)).injOn (v.abv.nonneg _) zero_le_one
    have h := mem_SUnits.mp a.property v hv
    rw [← hy] at h
    simpa using h

include hζ in
lemma finite_detect (hs : s.Finite) :
    ∃ t : Set Nat.Primes, t.Finite ∧
      ∀ a : SUnits K s,
        (∀ v : FinPlace K, v.resPrime ∈ t → ∃ y, y^n = (fin v).algebraUnits a) →
        ∃ y, y^n = a := by
  have : Finite (places K s) := places_finite hs
  have : Group.FG (SUnits K s) :=
    GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  let U := (powMonoidHom (α := SUnits K s) n).range
  have : U.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ (NeZero.ne n)
  let Q := {x : (SUnits K s) ⧸ U // x ≠ 1}
  have h (x : Q) : ∃ v : FinPlace K, ∀ a : SUnits K s, (a : _ ⧸ U) = x.val →
      ¬ ∃ y, y^n = (fin v).algebraUnits a := by
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective U x.val
    have : ¬ ∀ v : FinPlace K, ∃ y, y^n = (fin v).algebraUnits b := by
      intro he
      exact x.property (hb.symm.trans ((QuotientGroup.eq_one_iff _).mpr
        (unit_pow.mpr (pow_of_local hζ b he))))
    obtain ⟨v,hv⟩ := not_forall.mp this
    refine ⟨v, ?_⟩
    rintro a ha ⟨y,hy⟩
    obtain ⟨z,hz⟩ : b / a ∈ U := QuotientGroup.eq_iff_div_mem.mp (hb.trans ha.symm)
    have he : (b : Kˣ) = (z : Kˣ)^n * a := congrArg Subtype.val (div_eq_iff_eq_mul.mp hz.symm)
    exact hv ⟨(fin v).algebraUnits z * y, by rw [he, map_mul, map_pow, mul_pow, hy]⟩
  choose v hv using h
  refine ⟨_, Set.finite_range (fun x => (v x).resPrime), fun a ha => ?_⟩
  by_contra he
  let x : Q := ⟨a, (QuotientGroup.eq_one_iff _).not.mpr he⟩
  exact hv x a rfl (ha _ ⟨x,rfl⟩)

open Idele

/-- Injectivity of S-localization on classes modulo nth powers. -/
def Detects (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ)
    (s : Set Nat.Primes) : Prop :=
  ∀ a : SUnits K s, (∃ y, y^n = block (places K s) (diag a)) → ∃ y, y^n = a

include hζ in
theorem exists_detects (hs : s.Finite) (hc : Clears K s) :
    ∃ t, t.Finite ∧ s ⊆ t ∧ Detects K n t := by
  obtain ⟨u,hu,h⟩ := finite_detect hζ hs
  let t := s ∪ u
  have ht : (places K t).Finite := places_finite (hs.union hu)
  refine ⟨t, hs.union hu, Set.subset_union_left, ?_⟩
  rintro a ⟨x,hx⟩
  -- Use a packed nth root. Modulo old level it is diagonal.
  let z := packs (places K t) ht x
  obtain ⟨y,hy,b,hb⟩ := hc.factor z
  have ha := (diag_mem_restricted t _).mpr a.property
  have htail : diag a / z^n ∈ tail (places K t) := by
    unfold z
    rw [← map_pow, hx]
    exact div_packs_block_mem_tail ht ha
  have hd : a.val / b^n ∈ SUnits K s := by
    rw [← diag_mem_restricted, map_div, map_pow]
    have he : diag a / z^n ∈ restricted K s := tail_le_level _ _ htail
    have := (restricted K s).mul_mem he ((restricted K s).pow_mem hy n)
    rw [hb, mul_pow, mul_comm, ← mul_div_assoc] at this
    simpa using this
  obtain ⟨c,hc'⟩ : ∃ c, c^n = (⟨_,hd⟩ : SUnits K s) := by
    apply h
    intro v hv
    let w : places K t := ⟨fin v,(fin_mem_places v).mpr (.inr hv)⟩
    have hw : (x w)^n = (fin v).algebraUnits a := congrFun hx w
    refine ⟨x w / (fin v).algebraUnits b, ?_⟩
    change _ = (fin v).algebraUnits (a / b^n)
    rw [div_pow, hw, map_div, map_pow]
  refine unit_pow.mpr ⟨c * b, ?_⟩
  rw [mul_pow]
  exact (div_eq_iff_eq_mul.mp (congrArg Subtype.val hc').symm).symm

end OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
