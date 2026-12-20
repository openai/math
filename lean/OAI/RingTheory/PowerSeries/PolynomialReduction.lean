module

public import OAI.RingTheory.PowerSeries.Polynomial
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Filtration

/-!
# Polynomial reduction along a Frobenius recursion

In characteristic `p`, let `B` be a domain with an ideal `I`, working in
power series over a larger domain `R` obtained by allowing denominators.
Suppose `y` is over `B`, polynomial mod `I`, and (separable recursion)
`y ∈ B[X,y^p]`. Then every `z ∈ R[X,y]` which is over `B` is polynomial mod `I`.

After clearing a denominator `d`, we track `y` and `d*z` in a finitely
generated subring of `B`, bootstrap polynomiality mod every power of
the contracted ideal, and use Artin–Rees to divide back by `d`.
-/

@[expose] public section
noncomputable section
namespace OAI.RingTheory.PowerSeries

open Filter _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- Power series defined over `B` whose image modulo `I` is polynomial. -/
def polynomialMod (B : Subring R) (I : Ideal B) : Subring R⟦X⟧ :=
  (polynomialSubring.comap (PowerSeries.map (Ideal.Quotient.mk I))).map (PowerSeries.map B.subtype)

theorem mem_polynomialMod {B : Subring R} {I : Ideal B} {f : R⟦X⟧} :
    f ∈ polynomialMod B I ↔ ∃ h : ∀ n, coeff n f ∈ B, ∀ᶠ n in atTop, (⟨_, h n⟩ : B) ∈ I := by
  simp only [polynomialMod, Subring.mem_map, Subring.mem_comap, mem_polynomialSubring,
    isPolynomial_iff_eventually, coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simp [hg]
  · rintro ⟨h, he⟩
    refine ⟨mk (fun n => ⟨_, h n⟩), ?_, ?_⟩
    · simpa only [coeff_mk]
    · ext; simp

private theorem X_mem_polynomialMod (B : Subring R) (I : Ideal B) : X ∈ polynomialMod B I :=
  Subring.mem_map.mpr ⟨X, Subring.mem_comap.mpr (by rw [map_X]; exact isPolynomial_X), map_X _⟩

private theorem C_mem_polynomialMod (B : Subring R) (I : Ideal B) (a : R) (ha : a ∈ B) :
    C a ∈ polynomialMod B I :=
  Subring.mem_map.mpr ⟨C ⟨a, ha⟩, Subring.mem_comap.mpr (by rw [map_C]; exact isPolynomial_C _), by simp⟩

private def jet (B : Subring R) (n : ℕ) : Subring R⟦X⟧ where
  carrier := {f | ∀ k, k ≤ n → coeff k f ∈ B}
  zero_mem' := by intro k _; simp
  one_mem' := by intro k _; simp [coeff_one, apply_ite]
  add_mem' hf hg := by intro k hk; rw [map_add]; exact add_mem (hf k hk) (hg k hk)
  neg_mem' hf := by intro k hk; rw [map_neg]; exact neg_mem (hf k hk)
  mul_mem' hf hg := by
    intro k hk; rw [coeff_mul]
    refine sum_mem fun ij hij => ?_
    have := Finset.mem_antidiagonal.mp hij
    exact mul_mem (hf _ (by omega)) (hg _ (by omega))

/-- `f ∈ B[X,a]`. -/
def GeneratedOver (B : Subring R) (a f : R⟦X⟧) : Prop :=
  ∀ T : Subring R⟦X⟧, X ∈ T → (∀ b ∈ B, C b ∈ T) → a ∈ T → f ∈ T

variable {B : Subring R} {y z : R⟦X⟧}

private theorem coeff_pow_char (p : ℕ) [Fact p.Prime] [CharP R p] (m : ℕ) :
    coeff m (y ^ p) = if p ∣ m then coeff (m / p) y ^ p else 0 := by
  simpa only [pow_one] using coeff_char_pow_iterate p 1 m y

private theorem coeffs_over (p : ℕ) [Fact p.Prime] [CharP R p]
    (he : GeneratedOver B (y ^ p) y) (h0 : coeff 0 y ∈ B) : ∀ n, coeff n y ∈ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact h0
    suffices y ∈ jet B n from this n le_rfl
    apply he
    · intro k _; simp [coeff_X, apply_ite]
    · intro b hb k _; simp [coeff_C, apply_ite, hb]
    · intro k hk
      rw [coeff_pow_char]
      split
      · exact pow_mem (ih _ ((Nat.div_le_div_right hk).trans_lt
          (Nat.div_lt_self hn (Fact.out : p.Prime).one_lt))) _
      · exact zero_mem _

private theorem mem_polynomialMod_pow (p : ℕ) [Fact p.Prime] [CharP R p]
    (he : GeneratedOver B (y ^ p) y) {I : Ideal B} (hy : y ∈ polynomialMod B I) (n : ℕ) :
    y ∈ polynomialMod B (I ^ (n + 1)) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    refine he _ (X_mem_polynomialMod ..) (C_mem_polynomialMod _ _) ?_
    obtain ⟨hc, hc'⟩ := mem_polynomialMod.mp ih
    obtain ⟨hp, _⟩ := mem_polynomialMod.mp (pow_mem ih p)
    refine mem_polynomialMod.mpr ⟨hp, ?_⟩
    have pp := (Fact.out : p.Prime)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hc'
    refine eventually_atTop.mpr ⟨m * p, fun k hk => ?_⟩
    have : (⟨_, hp k⟩ : B) = if p ∣ k then (⟨_, hc (k / p)⟩ : B) ^ p else 0 :=
      Subtype.ext (by by_cases h : p ∣ k <;> simp [coeff_pow_char, h])
    rw [this]
    split
    · have hk' := Ideal.pow_mem_pow (hm _ ((Nat.le_div_iff_mul_le pp.pos).mpr hk)) p
      rw [← pow_mul] at hk'
      exact Ideal.pow_le_pow_right
        ((show n + 1 + 1 ≤ (n + 1) * 2 by omega).trans (Nat.mul_le_mul_left _ pp.two_le)) hk'
    · exact zero_mem _

private theorem eventually_generatedOver {ι : Type*} {l : Filter ι} (hz : GeneratedOver B y z)
    (S : ι → Subring R) (hS : ∀ b ∈ B, ∀ᶠ i in l, b ∈ S i) :
    ∀ᶠ i in l, GeneratedOver (S i) y z := by
  let T : Subring R⟦X⟧ :=
    { carrier := {f | ∀ᶠ i in l, GeneratedOver (S i) y f}
      zero_mem' := Eventually.of_forall (fun _ _ _ _ _ => zero_mem _)
      one_mem' := Eventually.of_forall (fun _ _ _ _ _ => one_mem _)
      add_mem' hf hg := (hf.and hg).mono fun _ ⟨a, b⟩ _ x c h => add_mem (a _ x c h) (b _ x c h)
      neg_mem' hf := hf.mono fun _ a _ x c h => neg_mem (a _ x c h)
      mul_mem' hf hg := (hf.and hg).mono fun _ ⟨a, b⟩ _ x c h => mul_mem (a _ x c h) (b _ x c h) }
  exact hz T (Eventually.of_forall fun _ _ x _ _ => x)
    (fun b hb => (hS b hb).mono fun _ h _ _ c _ => c _ h)
    (Eventually.of_forall fun _ _ _ _ h => h)

variable [IsDomain R]

private theorem clear_denoms (hz : GeneratedOver ⊤ y z)
    (hd : ∀ a, ∃ d ∈ B, d ≠ 0 ∧ d * a ∈ B) :
    ∃ d ∈ B, d ≠ 0 ∧ GeneratedOver B y (C d * z) := by
  let T : Subring R⟦X⟧ :=
    { carrier := {f | ∃ d ∈ B, d ≠ 0 ∧ GeneratedOver B y (C d * f)}
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp [GeneratedOver]⟩
      one_mem' := ⟨1, one_mem _, one_ne_zero, by simp [GeneratedOver]⟩
      add_mem' := by
        rintro f g ⟨d, dB, d0, hf⟩ ⟨e, eB, e0, hg⟩
        refine ⟨d * e, mul_mem dB eB, mul_ne_zero d0 e0, fun _ x c h => ?_⟩
        rw [map_mul, mul_add, mul_assoc, mul_assoc, mul_left_comm _ _ f]
        exact add_mem (mul_mem (c _ eB) (hf _ x c h)) (mul_mem (c _ dB) (hg _ x c h))
      neg_mem' := by
        rintro f ⟨d, dB, d0, hf⟩
        exact ⟨d, dB, d0, fun _ x c h => by rw [mul_neg]; exact neg_mem (hf _ x c h)⟩
      mul_mem' := by
        rintro f g ⟨d, dB, d0, hf⟩ ⟨e, eB, e0, hg⟩
        refine ⟨d * e, mul_mem dB eB, mul_ne_zero d0 e0, fun _ x c h => ?_⟩
        rw [map_mul, mul_mul_mul_comm]
        exact mul_mem (hf _ x c h) (hg _ x c h) }
  apply hz T
  · exact ⟨1, one_mem _, one_ne_zero, fun _ x _ _ => by simpa⟩
  · intro a _
    obtain ⟨d, dB, d0, h⟩ := hd a
    exact ⟨d, dB, d0, fun _ _ c _ => by rw [← map_mul]; exact c _ h⟩
  · exact ⟨1, one_mem _, one_ne_zero, fun _ _ _ h => by simpa⟩

/-- Division by a fixed denominator: Artin–Rees over the smaller ring. -/
private theorem cancel {S T : Type*} [CommRing S] [IsNoetherianRing S] [CommRing T] [IsDomain T]
    (i : S →+* T) (I : Ideal T) (d : T) (hd : d ≠ 0) :
    ∃ n : ℕ, ∀ a ∈ (I.comap i) ^ (n + 1), ∀ b, i a = d * b → b ∈ I := by
  let P := I.comap i
  let J := (Ideal.span {d}).comap i
  obtain ⟨n, hn⟩ := P.exists_pow_inf_eq_pow_smul J
  have h : P ^ (n + 1) ⊓ J ≤ (Ideal.span {d} * I).comap i := by
    specialize hn (n + 1) (Nat.le_succ _)
    simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at hn
    rw [hn, mul_comm]
    refine Ideal.mul_le.mpr (fun a ha b hb => ?_)
    rw [Ideal.mem_comap, map_mul]
    exact Ideal.mul_mem_mul ha.2 hb
  refine ⟨n, fun a ha b hab => ?_⟩
  obtain ⟨b', hb', hb⟩ := Ideal.mem_span_singleton_mul.mp
    (h ⟨ha, Ideal.mem_span_singleton.mpr ⟨b, hab⟩⟩)
  rwa [mul_left_cancel₀ hd (hb.trans hab)] at hb'

/-- Polynomiality modulo `I` passes from `y` to series in `R[X, y]` defined over `B`,
provided `y ∈ B[X, y^p]` and every element of `R` admits a denominator in `B`. -/
theorem mem_polynomialMod_of_generatedOver (p : ℕ) [Fact p.Prime] [CharP R p]
    (hd : ∀ a, ∃ d ∈ B, d ≠ 0 ∧ d * a ∈ B)
    {I : Ideal B} (hy : y ∈ polynomialMod B I) (he : GeneratedOver B (y ^ p) y)
    (hz : GeneratedOver ⊤ y z) (hz' : ∀ n, coeff n z ∈ B) : z ∈ polynomialMod B I := by
  classical
  obtain ⟨d, dB, d0, hw⟩ := clear_denoms hz hd
  obtain ⟨hc, ht⟩ := mem_polynomialMod.mp hy

  -- Pass to a suitable finitely generated subring.
  let subs := fun s : Finset B => Subring.closure (B.subtype '' (s : Set B))
  have hs : ∀ b ∈ B, ∀ᶠ s in atTop, b ∈ subs s := by
    intro b hb
    filter_upwards [eventually_ge_atTop ({⟨b, hb⟩} : Finset B)] with s hs
    exact Subring.subset_closure ⟨_, hs (Finset.mem_singleton_self _), rfl⟩
  obtain ⟨s, h0, he, hw⟩ := ((hs _ (hc 0)).and
    ((eventually_generatedOver he subs hs).and (eventually_generatedOver hw subs hs))).exists
  have : IsNoetherianRing (subs s) :=
    is_noetherian_subring_closure _ ((Finset.finite_toSet _).image _)
  have hsub : subs s ≤ B := Subring.closure_le.mpr (by rintro _ ⟨b, _, rfl⟩; exact b.property)
  let i := Subring.inclusion hsub
  let J := I.comap i

  obtain ⟨n, hcancel⟩ := cancel i I ⟨d, dB⟩ (fun h => d0 (congrArg Subtype.val h))
  have hbase : y ∈ polynomialMod (subs s) J := mem_polynomialMod.mpr ⟨coeffs_over p he h0, ht⟩
  have htail : C d * z ∈ polynomialMod (subs s) (J ^ (n + 1)) :=
    hw _ (X_mem_polynomialMod ..) (C_mem_polynomialMod _ _) (mem_polynomialMod_pow p he hbase n)
  obtain ⟨_, ht'⟩ := mem_polynomialMod.mp htail
  refine mem_polynomialMod.mpr ⟨hz', ht'.mono fun m hm => hcancel _ hm _ ?_⟩
  exact Subtype.ext (coeff_C_mul ..)

end OAI.RingTheory.PowerSeries
