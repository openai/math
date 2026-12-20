module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.DedekindDomain.Instances
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)


variable {p : Primes} {x : ℂ}

lemma primeZ (p : Primes) : Prime (p.val : ℤ) :=
  Nat.prime_iff_prime_int.mp p.prop

def atP (p : Primes) : Subring ℂ where
  carrier := {x | ∃ a : ℤ, ¬ (p.val:ℤ) ∣ a ∧ IsIntegral ℤ (a * x)}
  zero_mem' := ⟨1, (primeZ p).not_dvd_one, by simp [isIntegral_zero]⟩
  one_mem' := ⟨1, (primeZ p).not_dvd_one, by simp [isIntegral_one]⟩
  neg_mem' := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,ha,by rw [mul_neg]; exact hx.neg⟩
  mul_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,(primeZ p).not_dvd_mul ha hb, ?_⟩
    rw [Int.cast_mul,mul_mul_mul_comm]
    exact hx.mul hy
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,(primeZ p).not_dvd_mul ha hb, ?_⟩
    rw [Int.cast_mul, show (a:ℂ)*b*(x+y) = b*(a*x) + a*(b*y) by ring]
    exact ((isIntegral_intCast b).mul hx).add ((isIntegral_intCast a).mul hy)


lemma atP_of (hx : IsIntegral ℤ x) : x ∈ atP p :=
  ⟨1, (primeZ p).not_dvd_one, by simpa⟩

lemma atP_pow {n : ℕ} (hn : n ≠ 0) (hx : x^n ∈ atP p) :
    x ∈ atP p := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain _|n := n
  · contradiction
  refine ⟨a,ha,IsIntegral.of_pow (Nat.succ_pos n) ?_⟩
  rw [mul_pow,pow_succ (a:ℂ),mul_assoc]
  exact ((isIntegral_intCast a).pow _).mul hx

lemma atP_inv {a : ℤ} (ha : ¬ (p.val:ℤ) ∣ a) : (a:ℂ)⁻¹ ∈ atP p := by
  refine ⟨a,ha,?_⟩
  have : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  rw [mul_inv_cancel₀ (by exact_mod_cast this)]
  exact isIntegral_one

lemma atP_map (σ : ℂ →+* ℂ) (hx : x ∈ atP p) : σ x ∈ atP p := by
  obtain ⟨a,ha,hx⟩ := hx
  refine ⟨a,ha,?_⟩
  have e : IsIntegral ℤ (σ (a*x)) := hx.map σ.toIntAlgHom
  simpa only [map_mul, map_intCast] using e


lemma integral_of_loc (h : ∀ p, x ∈ atP p) : IsIntegral ℤ x := by
  let I : Ideal ℤ := {
    carrier := {a | IsIntegral ℤ (a*x)}
    zero_mem' := by simp [isIntegral_zero]
    add_mem' := by
      simp only [Set.mem_ofPred_eq, Int.cast_add, add_mul]
      exact fun ha hb => ha.add hb
    smul_mem' := by
      simp only [Set.mem_ofPred_eq, smul_eq_mul, Int.cast_mul, mul_assoc]
      exact fun a _ hb => (isIntegral_intCast a).mul hb }
  obtain ⟨b,hb⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {b} at hb
  have hu : IsUnit b := by
    rw [Int.isUnit_iff_natAbs_eq]
    by_contra hn
    obtain ⟨d,hd,hdb⟩ := Int.exists_prime_and_dvd hn
    obtain ⟨a,ha,ha'⟩ := h ⟨d.natAbs, Int.prime_iff_natAbs_prime.mp hd⟩
    have hai : a ∈ I := ha'
    rw [hb,Ideal.mem_span_singleton] at hai
    exact ha (by simpa using hdb.trans hai)
  have : (1:ℤ) ∈ I := by
    rw [hb,Ideal.mem_span_singleton]
    exact hu.dvd
  change IsIntegral ℤ ((↑(1:ℤ):ℂ)*x) at this
  simpa using this

/-- Elements of L integral at p. -/
def stock (L : Subfield ℂ) (p : Primes) : Subring ℂ :=
  L.toSubring ⊓ atP p

variable {L : Subfield ℂ}
open NumberField

lemma mem_stock : x ∈ stock L p ↔ x ∈ L ∧ x ∈ atP p := .rfl

def lamp (L : Subfield ℂ) : (𝓞 L) →+* ℂ :=
  L.subtype.comp (algebraMap _ L)


lemma lamp_mem (a : 𝓞 L) : lamp L a ∈ L := a.val.property

lemma lamp_integral (a : 𝓞 L) : IsIntegral ℤ (lamp L a) :=
  show IsIntegral ℤ (L.subtype.toIntAlgHom a.val) from
    (show IsIntegral ℤ (a.val) from a.property).map _

lemma lamp_injective : Function.Injective (lamp L) :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

lemma lamp_range (h : x ∈ L) (hi : IsIntegral ℤ x) : ∃ a, lamp L a = x :=
  ⟨⟨⟨x,h⟩, (isIntegral_algHom_iff L.subtype.toIntAlgHom
    (fun _ _ => Subtype.ext)).mp hi⟩, rfl⟩

instance [NumberField L] : IsPrincipalIdealRing (stock L p) := by
  let P : Ideal ℤ := Ideal.span {(p.val : ℤ)}
  have : P.IsPrime := (Ideal.span_singleton_prime (primeZ p).ne_zero).mpr (primeZ p)
  let f : 𝓞 L →+* stock L p := (lamp L).codRestrict _ fun a =>
    mem_stock.mpr ⟨lamp_mem a, atP_of (lamp_integral a)⟩
  let : Algebra (𝓞 L) (stock L p) := f.toAlgebra
  let S := Algebra.algebraMapSubmonoid (𝓞 L) P.primeCompl
  have : IsLocalization S (stock L p) := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨_,a,ha,rfl⟩
      have hn : ¬ (p.val : ℤ) ∣ a := mt Ideal.mem_span_singleton.mpr ha
      have ha' : a ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
      change IsUnit (f (a:𝓞 L))
      rw [map_intCast]
      refine isUnit_iff_exists_inv.mpr ⟨⟨(a:ℂ)⁻¹, mem_stock.mpr
        ⟨inv_mem (intCast_mem ..), atP_inv hn⟩⟩,Subtype.ext ?_⟩
      simpa using mul_inv_cancel₀ (show (a:ℂ) ≠ 0 by exact_mod_cast ha')
    · rintro ⟨y,h⟩
      obtain ⟨hL,a,ha,hi⟩ := mem_stock.mp h
      obtain ⟨b,hb⟩ := lamp_range (L:=L) (mul_mem (intCast_mem ..) hL) hi
      refine ⟨⟨b, ⟨a, a, mt Ideal.mem_span_singleton.mp ha, rfl⟩⟩, Subtype.ext ?_⟩
      change y * lamp L a = lamp L b
      rw [hb, map_intCast, mul_comm]
    · intro a b hab
      have e : a = b := lamp_injective (congrArg (Subtype.val : stock L p → ℂ) hab)
      exact ⟨1, by rw [e]⟩
  have hS : S ≤ nonZeroDivisors _ := by
    intro a ha
    have := IsLocalization.map_units (stock L p) (⟨a, ha⟩ : S)
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    exact this.ne_zero (map_zero _)
  have := IsLocalization.isDedekindDomain _ hS (stock L p)
  apply IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 L) P

  exact mt Ideal.span_singleton_eq_bot.mp (primeZ p).ne_zero

/-- A small alphabet to read residues. -/
abbrev Alphabet (L : Subfield ℂ) (m : ℕ) :=
  𝓞 L ⧸ Ideal.span {(m : 𝓞 L)}

lemma card_Alphabet (L : Subfield ℂ) [NumberField L] (m : ℕ) :
    Nat.card (Alphabet L m) = m ^ Module.finrank ℚ L := by
  rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
  rfl

def spells {m : ℕ} (x : ℂ) (b : Alphabet L m) : Prop :=
  ∃ a : 𝓞 L, Ideal.Quotient.mk _ a = b ∧ lamp L a = x

lemma spells_exists {m : ℕ} (hx : x ∈ L) (hi : IsIntegral ℤ x) :
    ∃ b : Alphabet L m, spells x b := by
  obtain ⟨a,ha⟩ := lamp_range hx hi
  exact ⟨_,a,rfl,ha⟩

lemma spells_div {m : ℕ} {y : ℂ} {b : Alphabet L m} (hx : spells x b) (hy : spells y b)
    (hm : m ≠ 0) : IsIntegral ℤ ((x-y)/m) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (ha.trans hc.symm))
  rw [← map_sub,hd,map_mul,map_natCast,mul_div_cancel_left₀ _ (by exact_mod_cast hm)]
  exact lamp_integral d


def Near (p : Primes) (x y : ℂ) := (x-y)/p.val ∈ atP p

lemma Near.symm {y} (h : Near p x y) : Near p y x := by
  unfold Near
  rw [← neg_sub,neg_div]
  exact neg_mem h

lemma Near.trans {y z} (h : Near p x y) (k : Near p y z) : Near p x z := by
  unfold Near
  rw [show x-z = x-y+(y-z) by ring, add_div]
  exact add_mem h k

def spellsNear (p : Primes) (x : ℂ) (b : Alphabet L p.val) : Prop :=
  ∃ y, Near p x y ∧ spells y b

lemma spellsNear_exists (hx : x ∈ stock L p) :
    ∃ b : Alphabet L p.val, spellsNear p x b := by
  obtain ⟨hL, a,ha,hi⟩ := mem_stock.mp hx
  obtain ⟨u,v,e⟩ := (primeZ p).coprime_iff_not_dvd.mpr ha
  obtain ⟨b,hb⟩ := spells_exists (m := p.val) (L := L)
    (mul_mem (intCast_mem ..) (mul_mem (intCast_mem ..) hL))
    ((isIntegral_intCast v).mul hi)
  refine ⟨b,_,?_,hb⟩
  have : (v:ℂ)*a = 1-u*p.val := by exact_mod_cast eq_sub_of_add_eq' e
  unfold Near
  rw [← mul_assoc,this, sub_mul, one_mul, sub_sub_cancel,
    mul_right_comm, mul_div_cancel_right₀ _ (by exact_mod_cast p.prop.ne_zero)]
  exact mul_mem (intCast_mem ..) (mem_stock.mp hx).2


lemma spellsNear_close {y : ℂ} {b : Alphabet L p.val}
    (hx : spellsNear p x b) (hy : spellsNear p y b) : Near p x y := by
  obtain ⟨_,ha,ha'⟩ := hx
  obtain ⟨_,hc,hc'⟩ := hy
  exact ha.trans (hc.trans (atP_of (spells_div hc' ha' p.prop.ne_zero))).symm

end OAI.NumberTheory.RankCircuits.XL.GK
