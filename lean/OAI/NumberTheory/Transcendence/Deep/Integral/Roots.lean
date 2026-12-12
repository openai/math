module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Groups
public import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Tilt
public import OAI.NumberTheory.Transcendence.Geo.Log.Assoc
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Root arguments for integral period evaluation

* Absolutely integrally closed domain ⇒ `FontaineBase` (for p ≠ 0).
* Valuation subring API for the above, including inverse-unit logs for
  pairs of nested valuations.
* Divisibility hypothesis `PMRoots` and construction of the power-chart
  log. This is how we equip Fontaine period rings at finite level with
  log structures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Deep
open Function

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {p : ℕ}

section AIC

open Polynomial

lemma IsAIC.range_integral (h : IsAIC R) [IsDomain S] [Algebra R S]
    {x : S} (hx : IsIntegral R x) : ∃ y, algebraMap R S y = x := by
  obtain ⟨q,hq,e⟩ := hx
  refine h.monic_induction (fun q => aeval x q = 0 → ∃ y, algebraMap R S y = x)
    (by simp) ?_ q hq e
  intro y q _ ih
  rw [map_mul]
  intro h
  rcases mul_eq_zero.mp h with hy|hq
  · exact ⟨y,(sub_eq_zero.mp (by simpa using hy)).symm⟩
  · exact ih hq

lemma IsAIC.normal (h : IsAIC R) [IsDomain R] : IsIntegrallyClosed R :=
  (isIntegrallyClosed_iff (FractionRing R)).mpr fun hx => h.range_integral hx

lemma IsAIC.cyclo (h : IsAIC R) (p : ℕ) [Fact p.Prime] : Nonempty (Cyclo p R) := by
  obtain ⟨K⟩ := h.exists_kummer p
  choose f hf using h.pow_surjective (NeZero.ne p)
  let z : ℕ → R
    | 0 => 1
    | n+1 => f^[n] K.ζ
  refine ⟨⟨z,rfl,?_,K.2⟩⟩
  rintro (_|n)
  · exact K.ζ_pow
  · change (f^[n+1] K.ζ)^p = _
    rw [iterate_succ_apply']
    exact hf _

theorem IsAIC.fontaineBase [IsDomain R] (h : IsAIC R) [Fact p.Prime] (hp : (p : R) ≠ 0) :
    FontaineBase p R where
  regular := IsRegular.of_ne_zero hp
  surj x := by
    obtain ⟨y,rfl⟩ := h.pow_surjective (NeZero.ne p) x
    exact ⟨y,by simp⟩
  closed _ n := by
    have := h.normal
    exact (IsIntegrallyClosed.pow_dvd_pow_iff (NeZero.ne (p^n))).mp
  cyclo := h.cyclo p

end AIC

variable {K : Type*} [Field K]

lemma aic_val (V : ValuationSubring K) [IsAlgClosed K] : IsAIC V :=
  IsAIC.of_isIntegrallyClosedIn ((IsAIC.iff_isAlgClosed K).mpr inferInstance)

theorem fontaineBase_valuation (V : ValuationSubring K) [IsAlgClosed K] [Fact p.Prime]
    (hp : (p : K) ≠ 0) : FontaineBase p V :=
  (aic_val V).fontaineBase fun hc =>
    hp (by simpa using congrArg (algebraMap V K) hc)

namespace Cyclo

variable [Fact p.Prime]

lemma val_mem (e : Cyclo p K) (V : ValuationSubring K) (n : ℕ) :
    e.z n ∈ V := by
  have hy : IsIntegral V (e.z n ^ (p ^ n)) := (e.pow_root n).symm ▸ isIntegral_one
  obtain ⟨y,h⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (NeZero.pos (p ^ n)) hy
  rw [← h]
  exact y.property

def valuationRestriction (e : Cyclo p K) (V : ValuationSubring K) : Cyclo p V where
  z n := ⟨_,e.val_mem V n⟩
  start := Subtype.ext e.start
  compat n := Subtype.ext (e.compat n)
  primitive := by
    apply IsFractionRing.injective V K
    rw [map_zero, map_sum]
    simp only [map_pow]
    exact e.primitive

@[simp] lemma valuationRestriction_z (e : Cyclo p K) (V : ValuationSubring K) (n) :
    ((e.valuationRestriction V).z n : K) = e.z n := rfl

end Cyclo

/-! ## Log power charts -/

/-- Divisibility hypotheses for integral period evaluation. -/
class PMRoots (p : ℕ) (P : Prelog R) : Prop where
  cancel : IsCancelMul P.M
  surj (n : ℕ) : Surjective (fun x : P.M => x ^ (p ^ n))
  rel {x y : P.M} (n : ℕ) : x ^ (p ^ n) = y ^ (p ^ n) →
    ∃ z, z ^ (p ^ n) = 1 ∧ x = y * z

instance : PMRoots p (Prelog.triv R) where
  cancel := by change IsCancelMul Unit; infer_instance
  surj _ _ := ⟨(),rfl⟩
  rel _ _ := ⟨(),rfl,rfl⟩

lemma root_rel [IsDomain R] [IsIntegrallyClosed R] {q : ℕ} (hq : q ≠ 0)
    {x y : R} (e : x^q = y^q) :
    ∃ z, z^q = 1 ∧ x = y * z := by
  obtain ⟨z,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff hq).mp (dvd_of_eq e.symm)
  by_cases hy : y = 0
  · exact ⟨1, by simp [hy]⟩
  exact ⟨z, mul_left_cancel₀ (pow_ne_zero q hy)
    (by rw [← mul_pow, e, mul_one]), rfl⟩

theorem IsAIC.pmRoots [Fact p.Prime] [IsDomain R]
    (h : IsAIC R) (i : R →+* S) (hi : Injective i) : PMRoots p (Prelog.invUnits i) where
  cancel := Prelog.invUnits_cancel hi
  surj n x := by
    obtain ⟨y,e⟩ := h.pow_surjective (NeZero.ne (p^n)) x.val
    beta_reduce at e
    have hu : IsUnit (i y ^ (p^n)) := by rw [← map_pow,e]; exact x.property
    exact ⟨⟨y,(isUnit_pow_iff (NeZero.ne (p^n))).mp hu⟩,Subtype.ext e⟩
  rel {x y} n e := by
    have := h.normal
    obtain ⟨z,hz,t⟩ := root_rel (NeZero.ne (p^n)) (congrArg Subtype.val e)
    have hu : IsUnit z := (isUnit_pow_iff (NeZero.ne (p^n))).mp (by rw [hz]; simp)
    exact ⟨⟨z,hu.map i⟩,Subtype.ext hz,Subtype.ext t⟩

namespace PowerChart

variable (P : Prelog R) (τ : R →* S)

/-- Change the log chart using a multiplicative map (no additivity required). -/
abbrev twists : Prelog S where
  M := P.M
  α := τ.comp P.α

/-- Log associated to the changed chart. -/
abbrev powerLog : Prelog S := (twists P τ).assoc

lemma isLog : (powerLog P τ).IsLog := (twists P τ).assoc_isLog

lemma cancel [h : IsCancelMul P.M] : IsCancelMul (powerLog P τ).M := by
  have : IsCancelMul (twists P τ).M := h
  infer_instance

/-- Chart symbol in the power log. -/
def symb : P.M →* (powerLog P τ).M := (twists P τ).toAssoc.map

@[simp] lemma α_symb (x) :
    (powerLog P τ).α (symb P τ x) = τ (P.α x) :=
  (twists P τ).α_toAssoc x

section Lift

variable {P τ} {Q : Prelog T} {g : S →+* T}

/-- Map out of power log, given symbols in the target. -/
def extend (hq : Q.IsLog) (m : P.M →* Q.M)
    (h : ∀ x, Q.α (m x) = g (τ (P.α x))) : (powerLog P τ).Hom Q g :=
  (show (twists P τ).Hom Q g from ⟨m,h⟩).liftAssoc hq

@[simp] lemma extend_symb (hq : Q.IsLog) (m : P.M →* Q.M)
    (h : ∀ x, Q.α (m x) = g (τ (P.α x))) (x) :
    (extend hq m h).map (symb P τ x) = m x :=
  (show (twists P τ).Hom Q g from ⟨m,h⟩).liftAssoc_toAssoc hq x

lemma ext (hq : Q.IsLog) {φ ψ : (powerLog P τ).Hom Q g}
    (h : ∀ x, φ.map (symb P τ x) = ψ.map (symb P τ x)) :
    φ = ψ :=
  Prelog.Hom.assoc_ext hq h

end Lift

section Contract

variable (p) {P τ} {Q : Prelog T} {g : S →+* T}
variable [h : PMRoots p P] (n : ℕ) (f : R →+* T)
variable (ψ : (powerLog P τ).Hom Q g) (hq : Q.IsLog)
variable (e : ∀ a, g (τ a) = f (a ^ (p ^ n)))

include h hq e in
lemma exists_contract :
    ∃ φ : P.Hom Q f, ∀ m, φ.map (m ^ (p ^ n)) = ψ.map (symb P τ m) := by
  let w := ψ.map.comp (symb P τ)
  have cw (x) : Q.α (w x) = f (P.α (x ^ (p ^ n))) := by
    rw [map_pow, ← e, ← α_symb]; exact ψ.comm _
  have kw {x y} (eq : x ^ (p ^ n) = y ^ (p ^ n)) : w x = w y := by
    obtain ⟨z,hz,rfl⟩ := h.rel n eq
    have hu : w z = 1 := by
      apply hq.inj <;> simp [cw, hz]
    rw [map_mul, hu, mul_one]
  have : ∀ x : P.M, ∃ y, y ^ (p ^ n) = x := h.surj n
  choose r hr using this
  refine ⟨⟨⟨⟨fun x => w (r x), ?_⟩, ?_⟩,?_⟩,?_⟩
  · exact (kw (by rw [hr, one_pow])).trans (map_one w)
  · exact fun x y => (kw (by rw [hr, mul_pow, hr, hr])).trans (map_mul w ..)
  · intro m
    change Q.α (w (r m)) = _
    rw [cw, hr]
  · exact fun m => kw (hr _)

/-- If the power chart base-changes at the ring level to just the chart
of `P` raised to the q-th power, we can base-change at the log level.
The key input is exact q-divisibility modulo units, `PMRoots`. -/
def contract : P.Hom Q f :=
  (exists_contract p n f ψ hq e).choose

lemma contract_pow (x) :
    (contract p n f ψ hq e).map (x ^ (p ^ n)) = ψ.map (symb P τ x) :=
  (exists_contract p n f ψ hq e).choose_spec x

lemma contract_strict (hs : ψ.IsStrict) : (contract p n f ψ hq e).IsStrict := by
  let A := P.push f
  have ha := A.assoc_isLog
  let j : P.M →* A.assoc.M := A.toAssoc.map
  let m := j.comp (powMonoidHom (p ^ n))
  have hm (x : P.M) : A.assoc.α (m x) = g (τ (P.α x)) := by
    change A.assoc.α (A.toAssoc.map _) = _
    rw [Prelog.α_toAssoc, e]
    change f (P.α (x ^ (p ^ n))) = _
    rw [map_pow]
  let t : (powerLog P τ).Hom A.assoc g := extend ha m hm
  refine .criterion (hs.desc ha (RingHom.id _) t) ?_ ?_
  · intro x
    obtain ⟨x,rfl⟩ := h.surj n x
    rw [contract_pow, hs.desc_apply]
    exact extend_symb ha m hm x
  · intro a b hab
    apply hs.ext Q.assoc_isLog
    have hh : a.comp ψ = b.comp ψ := by
      refine ext Q.assoc_isLog fun x => ?_
      change a.map (ψ.map _) = b.map (ψ.map _)
      rw [← contract_pow p n f ψ hq e, hab]
    exact fun x => congrArg (fun t => t.map x) hh

end Contract

end PowerChart

end OAI.NumberTheory.Transcendence.Deep
