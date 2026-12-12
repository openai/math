module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Finite determinacy of Kummer classes on a normal arithmetic surface

Also includes algebraic Hartogs for normal domains.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Deep.Jet

open IsLocalRing
open scoped nonZeroDivisors

variable {B K : Type*} [CommRing B] [Field K]
  [Algebra B K] [IsFractionRing B K]

local notation "ι" => algebraMap B K

section

variable [IsNoetherianRing B] [IsIntegrallyClosed B]

/-- In a Noetherian normal domain, regularity at height-one primes suffices. -/
lemma hartogs (x : K) (hx : ∀ p : Ideal B, p.IsPrime → p.height ≤ 1 →
    ∃ s ∉ p, x * ι s ∈ (ι).range) : x ∈ (ι).range := by
  by_contra hbad
  let D (z : K) : Ideal B := ((Algebra.linearMap B K).range).colon {z}
  have mem (z : K) (b : B) : b ∈ D z ↔ z * ι b ∈ (ι).range := by
    rw [Submodule.mem_colon_singleton, Algebra.smul_def, mul_comm]
    rfl
  have top (z : K) : D z = ⊤ ↔ z ∈ (ι).range := by
    rw [Ideal.eq_top_iff_one, mem, map_one, mul_one]
  have wf : WellFounded ((· > ·) : Ideal B → Ideal B → Prop) := IsNoetherian.wf inferInstance
  obtain ⟨_, ⟨z, rfl, hz, le⟩, max⟩ := wf.has_min
    {I | ∃ z, I = D z ∧ z ∉ (ι).range ∧ D x ≤ I}
    ⟨D x, x, rfl, hbad, le_rfl⟩
  have hp : (D z).IsPrime := by
    refine ⟨mt (top z).mp hz, ?_⟩
    intro a b hab
    by_cases ha : a ∈ D z
    · exact .inl ha
    have lt : D z ≤ D (z * ι a) := by
      intro c hc
      rw [mem, mul_right_comm]
      exact (ι).range.mul_mem ((mem ..).mp hc) ⟨_, rfl⟩
    rw [mem] at ha
    have not := max _ ⟨z * ι a, rfl, ha, le.trans lt⟩
    right
    rw [lt.eq_or_lt.resolve_right not, mem, mul_assoc, ← map_mul]
    exact (mem ..).mp hab
  obtain ⟨a, ha, b, eq, hb⟩ : ∃ a ∈ D z, ∃ b, ι b = z * ι a ∧ b ∉ D z := by
    by_contra! hh
    apply hz
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine isIntegral_of_smul_mem_submodule
      (Submodule.map (Algebra.linearMap B K) (D z)) ?_
      ((IsNoetherian.noetherian _).map _) z ?_
    · obtain ⟨⟨c, t⟩, ht⟩ := IsLocalization.surj B⁰ z
      exact (Submodule.ne_bot_iff _).mpr ⟨ι t, ⟨t, (mem ..).mpr ⟨_, ht.symm⟩, rfl⟩,
        (IsLocalization.map_units K t).ne_zero⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨b, eq⟩ := (mem ..).mp ha
      exact ⟨b, hh a ha b eq, eq⟩
  suffices (D z).height ≤ 1 by
    obtain ⟨s, hs, hs'⟩ := hx _ hp this
    exact hs (le ((mem ..).mpr hs'))
  apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
    (I := Ideal.span {a})
  refine ⟨⟨hp, (Ideal.span_singleton_le_iff_mem _).mpr ha⟩, ?_⟩
  rintro q ⟨hq, leq⟩ hle c hc
  obtain ⟨d, ed⟩ := (mem ..).mp hc
  have e : b * c = d * a := by
    apply IsFractionRing.injective B K
    rw [map_mul, map_mul, eq, ed, mul_right_comm]
  have hbc : b * c ∈ q :=
    e.symm ▸ q.mul_mem_left _ ((Ideal.span_singleton_le_iff_mem _).mp leq)
  exact (hq.mem_or_mem hbc).resolve_left fun h => hb (hle h)

end

private lemma avoid (S : Set (Ideal B)) (fin : S.Finite) (prime : ∀ p ∈ S, p.IsPrime)
    (I : Ideal B) (h : ∀ p ∈ S, ¬ I ≤ p) : ∃ y ∈ I, ∀ p ∈ S, y ∉ p := by
  by_contra! hh
  have iff := Ideal.subset_union_prime (f := id) (s := fin.toFinset) I I
    (fun p hp _ _ => prime p (fin.mem_toFinset.mp hp)) (I := I)
  rw [fin.coe_toFinset] at iff
  obtain ⟨p, hp, le⟩ := iff.mp (fun x hx => by
    obtain ⟨p,hp,hx'⟩ := hh x hx
    exact Set.mem_iUnion₂.mpr ⟨p,hp,hx'⟩)
  exact h p (fin.mem_toFinset.mp hp) le

section

variable [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]

lemma parameters (dim : ringKrullDim B ≤ 2) {f : B} (hf : f ≠ 0) (I : Ideal B)
    (hI : ∀ p : Ideal B, p.IsPrime → p.height ≤ 1 → f ∈ p → ¬ I ≤ p)
    (k : ℕ) :
    ∃ y ∈ I, (∀ p : Ideal B, p.IsPrime → p.height ≤ 1 → f ∈ p → y ∉ p) ∧
    ∃ z ∈ maximalIdeal B ^ k, ∃ N : ℕ,
      maximalIdeal B ^ N ≤ Ideal.span {f} ⊔ Ideal.span {y * z} := by
  let S : Set (Ideal B) := {p | p.IsPrime ∧ p.height ≤ 1 ∧ f ∈ p}
  have fin : S.Finite := by
    refine ((Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing B).subset ?_
    rintro p ⟨hp, ht, h⟩
    exact Ideal.mem_minimalPrimes_of_height_le ((p.span_singleton_le_iff_mem).mpr h)
      (ht.trans (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hf)))
  obtain ⟨y, hy, hy'⟩ := avoid S fin (fun p hp => hp.1) I fun p hp =>
    hI p hp.1 hp.2.1 hp.2.2
  obtain ⟨w, hw, hw'⟩ := avoid {p ∈ S | ¬ maximalIdeal B ≤ p}
    (fin.sep _) (fun p hp => hp.1.1) _ fun p hp => hp.2
  refine ⟨y, hy, fun p h h' h'' => hy' p ⟨h, h', h''⟩, w ^ k, Ideal.pow_mem_pow hw _, ?_⟩
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro p ⟨le, hp⟩
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at le
  by_contra h
  have ht := Ideal.height_add_one_le_of_lt_of_isPrime
    (lt_of_le_not_ge (le_maximalIdeal hp.ne_top) h)
  rw [← maximalIdeal_height_eq_ringKrullDim] at dim
  have bd : (maximalIdeal B).height ≤ 2 := WithBot.coe_le_coe.mp dim
  have hs : p ∈ S := ⟨hp, (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp (ht.trans bd), le.1⟩
  exact hw' p ⟨hs, h⟩ (hp.mem_of_pow_mem k ((hp.mem_or_mem le.2).resolve_left (hy' p hs)))

end

lemma clear_unit {p : Ideal B} [p.IsPrime] (u : (Localization.AtPrime p)ˣ) :
    ∃ s ∉ p, ∃ t ∉ p, u.val * algebraMap B _ s = algebraMap B _ t := by
  obtain ⟨⟨t,s⟩, eq⟩ := IsLocalization.surj p.primeCompl u.val
  refine ⟨s, s.2, t, ?_, eq⟩
  dsimp at eq
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p,
    ← eq, notMem_maximalIdeal]
  exact u.isUnit.mul (IsLocalization.map_units _ s)

section

variable [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]

lemma vertical_relation {p : Ideal B} [p.IsPrime] (ht : p.height ≤ 1)
    {q f : B} (hq : q ≠ 0) (hf : f ≠ 0) (hp : q ∈ p) :
    ∃ (m k : ℕ), m ≠ 0 ∧ ∃ s ∉ p, ∃ t ∉ p, f ^ m * s = q ^ k * t := by
  let L := Localization.AtPrime p
  let i := algebraMap B L
  have inj := IsLocalization.injective L p.primeCompl_le_nonZeroDivisors
  have hq' := (map_ne_zero_iff _ inj).mpr hq
  have hmq := (IsLocalization.AtPrime.to_map_mem_maximal_iff L p q).mpr hp
  have nm : maximalIdeal L ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨i q, hmq, hq'⟩
  have : IsDiscreteValuationRing L := by
    apply ((IsDiscreteValuationRing.TFAE L (mt isField_iff_maximalIdeal_eq.mp nm)).out 4 1).mp
    refine ⟨isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors,
      maximalIdeal L, ⟨nm, inferInstance⟩, ?_⟩
    rintro r ⟨nr, hr⟩
    apply r.eq_of_le_of_height_le (le_maximalIdeal hr.ne_top)
    rw [show (maximalIdeal L).height = p.height from WithBot.coe_injective (by
      rw [maximalIdeal_height_eq_ringKrullDim]
      exact IsLocalization.AtPrime.ringKrullDim_eq_height p L)]
    exact ht.trans (by simpa [Ideal.height_bot] using
      Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr nr))
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible L
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hq' hπ
  obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    ((map_ne_zero_iff _ inj).mpr hf) hπ
  refine ⟨m, k, fun e => notMem_maximalIdeal.mpr (hm.isUnit_iff.mpr (by simp [e])) hmq, ?_⟩
  have gap : (π ^ m) ^ k = (π ^ k) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
  obtain ⟨u, hu⟩ := ((hm.pow_pow.trans (Associated.of_eq gap)).trans hk.pow_pow.symm)
  obtain ⟨s, hs, t, ht, eq⟩ := clear_unit u
  exact ⟨s, hs, t, ht, inj (by rw [map_mul,map_mul,map_pow,map_pow,← hu,mul_assoc,eq])⟩

end

/-!
## Finite jet determinacy for a Kummer class

Situation: normal Noetherian local domain B of dimension ≤ 2;
class represented by f∈B nonzero modulo n-th powers of fractions.
It is unramified outside some divisor q=0.
σ an endomorphism (also of fraction field K) fixing q,
trivial on high jets.

Goal: σf/f is an n-th power up to unit.

Method: for suitable second parameter y, construct correction fraction v
with σf vⁿ integral and
  σf/f * (y*(1+z*v))ⁿ integral
(z∈B deep in maximal ideal). Hartogs then lets cancel y,
since y avoids height-one primes containing f. The resulting
σf/f * (1+z*v)ⁿ must be a unit by inspecting jets.

The construction of v uses only that σ fixes B/(f, yz).
With t general and σ fixing B/(f,t), we seek
  σf/f * (y+t*v)ⁿ integral.
Such y's form an ideal. To produce such a y outside a given height-one prime,
find a∈K, b∈B, with f aⁿ integral,
y=a*b integral off that prime (meaning: y∈B and y∉prime),
and σf/f * (σa*b)ⁿ integral functorially.
This is easy, from unramifiedness horizontally; vertically compare powers to q.
Then use σa*b−y ∈ (f,t)*(B+B*σa).
-/

local notation "R" => RingHom.range ι


omit [IsFractionRing B K] in
private lemma inc (x : B) : ι x ∈ R := ⟨_, rfl⟩

variable [IsIntegrallyClosed B]

private lemma saturated {m : ℕ} (hm : 0 < m) {x : K} (h : x ^ m ∈ R) : x ∈ R :=
  IsIntegrallyClosed.isIntegral_iff.mp
    ((IsIntegrallyClosed.isIntegral_iff.mpr h).of_pow hm)

omit [IsIntegrallyClosed B] [IsFractionRing B K] in
private lemma lat_mul {n : ℕ} {c x : K} (b : B) (hx : c * x ^ n ∈ R) :
    c * (ι b * x) ^ n ∈ R := by
  rw [mul_pow, mul_left_comm]
  exact (R).mul_mem ((R).pow_mem (inc b) _) hx

private lemma lat_add {n : ℕ} {c x y : K}
    (hx : c * x ^ n ∈ R) (hy : c * y ^ n ∈ R) :
    c * (x + y) ^ n ∈ R := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hx
  rw [add_pow, Finset.mul_sum]
  apply (R).sum_mem
  intro i hi
  have ei : i + (n - i) = n := Nat.add_sub_of_le
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [← mul_assoc]
  refine (R).mul_mem (saturated hn ?_) (natCast_mem _ _)
  have hh := (R).mul_mem ((R).pow_mem hx i) ((R).pow_mem hy (n-i))
  rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, ei] at hh
  rw [mul_pow, mul_pow, pow_right_comm x, pow_right_comm y]
  exact hh

variable (K) in
/-- The ideal of possible y's, uniformly in t and σ. -/
private def goodIdeal (f q : B) (d : ℕ) : Ideal B where
  carrier := { y | ∀ (t : B) (σ : K →+* K), σ (ι q) = ι q →
    (∀ b, ∃ u v, σ (ι b) = ι (b + f * u + t * v)) →
    ∃ v : K, σ (ι f) * v ^ (d+1) ∈ R ∧
      σ (ι f) / ι f * (ι y + ι t * v) ^ (d+1) ∈ R }
  zero_mem' := fun _ _ _ _ => ⟨0, by simp, by simp⟩
  add_mem' := by
    intro x y hx hy t σ h h'
    obtain ⟨v, hv, hv'⟩ := hx t σ h h'
    obtain ⟨w, hw, hw'⟩ := hy t σ h h'
    exact ⟨v+w, lat_add hv hw, by
      rw [map_add, mul_add, add_add_add_comm]; exact lat_add hv' hw'⟩
  smul_mem' := by
    intro b x hx t σ h h'
    obtain ⟨v, hv, hv'⟩ := hx t σ h h'
    exact ⟨ι b * v, lat_mul b hv, by
      rw [smul_eq_mul, map_mul, mul_left_comm (ι t), ← mul_add]
      exact lat_mul b hv'⟩

variable {f q : B} {d : ℕ}

private lemma good_of_factor (hf : ι f ≠ 0) {a : K} {b y : B} (hy : ι y = a * ι b)
    (ha : ι f * a ^ (d+1) ∈ R)
    (hab : ∀ σ : K →+* K, σ (ι q) = ι q → (∀ x ∈ R, σ x ∈ R) →
      σ (ι f) / ι f * (σ a * ι b) ^ (d+1) ∈ R) :
    y ∈ goodIdeal K f q d := by
  intro t σ hσ h
  have int : ∀ x ∈ R, σ x ∈ R := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨_, _, eq⟩ := h x
    exact ⟨_, eq.symm⟩
  have ha' := int _ ha
  rw [map_mul, map_pow] at ha'
  have lat (s t : B) : σ (ι f) * (ι s + ι t * σ a) ^ (d+1) ∈ R :=
    lat_add ((R).mul_mem (int _ (inc f)) ((R).pow_mem (inc s) _)) (lat_mul t ha')
  obtain ⟨s,u,hy'⟩ := h y
  obtain ⟨p,v,hb'⟩ := h b
  refine ⟨ι u + ι (-v) * σ a, lat .., ?_⟩
  let w := ι (-s) + ι p * σ a
  have eq : ι y + ι t * (ι u + ι (-v) * σ a) = σ a * ι b + ι f * w := by
    rw [hy, map_mul, hb'] at hy'
    unfold w
    simp only [map_add, map_mul, map_neg] at hy' ⊢
    linear_combination -hy'
  rw [eq]
  refine lat_add (hab σ hσ int) ?_
  have cancel : σ (ι f) / ι f * (ι f * w) ^ (d+1) =
      (ι f) ^ d * (σ (ι f) * w ^ (d+1)) := by
    rw [mul_pow, pow_succ' (ι f), mul_assoc (ι f), ← mul_assoc, div_mul_cancel₀ _ hf,
      mul_left_comm]
  rw [cancel]
  exact (R).mul_mem ((R).pow_mem (inc f) _) (lat ..)

private lemma horizontal {s t : B} {x : K} (hx : x ≠ 0) (hf : ι f ≠ 0)
    (eq : x ^ (d+1) * ι t = ι f * ι s) : s * t ∈ goodIdeal K f q d := by
  have ep : (ι t * x) ^ (d+1) = ι f * ι (s * t ^ d) := by
    rw [map_mul, map_pow, ← mul_assoc, ← eq, mul_pow, pow_succ (ι t)]
    ring
  obtain ⟨b, hb⟩ : ι t * x ∈ R :=
    saturated (Nat.succ_pos d) (ep.symm ▸ (R).mul_mem (inc _) (inc _))
  have em : ι f * (ι s / x) ^ (d+1) ∈ R := by
    refine ⟨t * s ^ d, ?_⟩
    rw [map_mul, map_pow, div_pow, pow_succ' (ι s), ← mul_div_assoc, ← mul_assoc, ← eq,
      mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
  refine good_of_factor hf (b := b) ?_ em ?_
  · rw [map_mul, hb, mul_comm (ι t), ← mul_assoc, div_mul_cancel₀ _ hx]
  · intro σ _ int
    rw [hb, mul_pow, ep, mul_left_comm _ (ι f), ← mul_assoc, div_mul_cancel₀ _ hf,
      ← mul_assoc, ← map_pow, ← map_mul]
    exact (R).mul_mem (int _ em) (inc _)

private lemma vertical {s t : B} {m k : ℕ} (hf : ι f ≠ 0) (hm : m ≠ 0)
    (eq : f ^ m * s = q ^ k * t) : s * t ∈ goodIdeal K f q d := by
  refine good_of_factor hf (map_mul _ _ _) ((R).mul_mem (inc _) ((R).pow_mem (inc _) _)) ?_
  intro σ h int
  have e := congrArg ι eq
  simp only [map_mul, map_pow] at e
  have e' := congrArg σ e
  simp only [map_mul, map_pow, h] at e'
  have key : (σ (ι f) / ι f) ^ m * (σ (ι s) * ι t) ∈ R := by
    rw [div_pow, div_mul_eq_mul_div, ← mul_assoc, e', mul_right_comm, ← e, mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hf)]
    exact (R).mul_mem (inc _) (int _ (inc _))
  have pos := Nat.pos_of_ne_zero hm
  apply saturated pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (Nat.succ_ne_zero d) hm)
  rw [mul_pow, ← pow_mul, hn, pow_succ', ← mul_assoc]
  exact (R).mul_mem key ((R).pow_mem ((R).mul_mem (int _ (inc _)) (inc _)) _)

variable [IsDomain B] [IsNoetherianRing B] [IsLocalRing B]

omit [IsDomain B] in
private lemma finish_correction (k : ℕ) (hk : f ^ (d+1) ∉ maximalIdeal B ^ k)
    (hf : ι f ≠ 0) {g y z : B} (hg : g - f ∈ maximalIdeal B ^ k)
    (hy : ∀ p : Ideal B, p.IsPrime → p.height ≤ 1 → f ∈ p → y ∉ p)
    (hz : z ∈ maximalIdeal B ^ k)
    {v : K} (hv : ι g * v ^ (d+1) ∈ R)
    (hv' : ι g / ι f * (ι y + ι (y*z) * v) ^ (d+1) ∈ R) :
    ∃ c : K, ∃ u : B, u-1 ∈ maximalIdeal B ∧ ι g / ι f * c ^ (d+1) = ι u := by
  let c := 1 + ι z * v
  obtain ⟨u, hu⟩ : ι g / ι f * c ^ (d+1) ∈ R := by
    apply hartogs
    intro p hp ht
    by_cases h : f ∈ p
    · refine ⟨y ^ (d+1), fun hh => hy p hp ht h (hp.mem_of_pow_mem _ hh), ?_⟩
      rw [map_pow, mul_assoc, ← mul_pow, mul_comm c, show ι y * c = ι y + ι (y*z) * v by
        simp [c, mul_add, mul_assoc]]
      exact hv'
    · refine ⟨f, h, ?_⟩
      rw [mul_right_comm, div_mul_cancel₀ _ hf]
      exact lat_add (by rw [one_pow, mul_one]; exact inc _) (lat_mul z hv)
  refine ⟨c, u, ?_, hu.symm⟩
  obtain ⟨b, hb⟩ : ι g * v ∈ R := by
    apply saturated (Nat.succ_pos d)
    rw [mul_pow, pow_succ, mul_assoc]
    exact (R).mul_mem ((R).pow_mem (inc _) _) hv
  have eq : u * f * g ^ d = (g + z*b) ^ (d+1) := by
    apply IsFractionRing.injective B K
    simp only [map_mul, map_add, map_pow, hu, hb]
    rw [mul_right_comm _ (c ^ _), div_mul_cancel₀ _ hf,
      mul_right_comm _ (c ^ _), ← pow_succ', ← mul_pow]
    congr 1
    rw [show c = 1 + ι z * v from rfl, mul_add, mul_one, mul_left_comm]
  by_contra h
  let mk := Ideal.Quotient.mk (maximalIdeal B ^ k)
  have e := congrArg mk eq
  simp only [map_mul, map_pow, map_add,
    show mk z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, zero_mul, add_zero,
    show mk g = mk f from Ideal.Quotient.eq.mpr hg] at e
  apply hk
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply ((notMem_maximalIdeal.mp h).map mk).mul_right_inj.mp
  change mk (u - 1) * mk (f ^ (d+1)) = _
  rw [map_sub, map_one, sub_mul, one_mul, map_pow, mul_zero]
  exact sub_eq_zero.mpr (by rw [mul_assoc, ← pow_succ'] at e; exact e)

/-- Main theorem. For σ preserving the divisor equation q and near identity
on a high jet, σf/f is a power up to a principal unit factor.
Horizontal hypothesis: f is a power up to a unit at height-one primes not over q. -/
lemma finite_jet (dim : ringKrullDim B ≤ 2) {n : ℕ} (hn : 0 < n)
    (hq : q ≠ 0) (hf : f ≠ 0)
    (hor : ∀ p : Ideal B, p.IsPrime → p.height ≤ 1 → q ∉ p →
      ∃ s ∉ p, ∃ t ∉ p, ∃ x : K, x ≠ 0 ∧ x ^ n * ι t = ι f * ι s) :
    ∃ N : ℕ, ∀ σ : K →+* K, σ (ι q) = ι q →
      (∀ x : B, ∃ y : B, y - x ∈ maximalIdeal B ^ N ∧ σ (ι x) = ι y) →
      ∃ c : K, ∃ u : B, u - 1 ∈ maximalIdeal B ∧
        σ (ι f) / ι f * c ^ n = ι u := by
  cases n with
  | zero => simp at hn
  | succ d =>
    have hf' := (map_ne_zero_iff _ (IsFractionRing.injective B K)).mpr hf
    have hI (p : Ideal B) (hp : p.IsPrime) (ht : p.height ≤ 1) (_ : f ∈ p) :
        ¬ goodIdeal K f q d ≤ p := by
      intro h
      by_cases hq' : q ∈ p
      · obtain ⟨m,k,hm,s,hs,t,ht,eq⟩ := vertical_relation ht hq hf hq'
        exact (hp.mul_notMem hs ht) (h (vertical hf' hm eq))
      · obtain ⟨s,hs,t,ht,x,hx,eq⟩ := hor p hp ht hq'
        exact (hp.mul_notMem hs ht) (h (horizontal hx hf' eq))
    obtain ⟨k, hk⟩ : ∃ k : ℕ, f ^ (d+1) ∉ maximalIdeal B ^ k := by
      by_contra! h
      have := (Ideal.mem_iInf).mpr h
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsMaximal.ne_top inferInstance)] at this
      exact pow_ne_zero _ hf this
    obtain ⟨y, hy, avoid, z, hz, N, hN⟩ := parameters dim hf _ hI k
    refine ⟨max N k, fun σ h h' => ?_⟩
    have jet (x : B) : ∃ u v, σ (ι x) = ι (x + f * u + y*z*v) := by
      obtain ⟨y', hy', eq⟩ := h' x
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp
        (hN (Ideal.pow_le_pow_right (le_max_left ..) hy'))
      obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha
      obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
      exact ⟨u,v, by rw [add_assoc,e,add_sub_cancel,eq]⟩
    obtain ⟨v,hv,hv'⟩ := hy _ σ h jet
    obtain ⟨g,hg,eq⟩ := h' f
    rw [eq] at hv hv' ⊢
    exact finish_correction k hk hf'
      (Ideal.pow_le_pow_right (le_max_right ..) hg) avoid hz hv hv'

end OAI.NumberTheory.Transcendence.Deep.Jet
