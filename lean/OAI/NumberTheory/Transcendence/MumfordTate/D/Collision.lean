module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resetting labels in D: occupancy and the potential function

We need the `sec:D.3` random-section argument only on average over conjugations,
not uniformly. Thus we don't use a concentration inequality; we prove a variant
of `lem:D-collision` sufficient for decreasing the mean density.

At a prime q the set of labels is an abelian group B of exponent q; it surjects onto
the group X of output bins. An output is occupied if there is at least one current
label in it. We can merge all labels over that output to any other single preimage. Then a
conjugation g acts on the new labels, scattering them over new outputs. If g moves
the kernel, randomizing the new representative over each occupied output results in
an occupancy problem with independent throws and diffuse probability vectors.

`reset`: Given a set of such primes define the potential as the fraction of outputs
occupied, averaged over primes. Fix small θ, with all q ≥ 1/θ. If at every prime
the kernel moves, we can choose representatives such that for a fraction at least θ²
of next conjugations:

* the potential drops by at least θ², or
* after this conjugation it is ≤ 32 θ.

The conjugations at the different primes need not be independent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Function Finset
open scoped BigOperators

section Fraction

variable {ι X : Type*}

/-- Fraction in a finite type. -/
def fraction (s : Set X) : ℝ := s.ncard / (Nat.card X : ℝ)

lemma fraction_nonneg (s : Set X) : 0 ≤ fraction s := by unfold fraction; positivity

lemma fraction_le_one [Finite X] (s : Set X) : fraction s ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast s.ncard_le_card) (by positivity)

lemma fraction_mono [Finite X] {s t : Set X} (h : s ⊆ t) : fraction s ≤ fraction t := by
  unfold fraction
  gcongr
  exact t.toFinite

lemma fraction_eq_expect [Fintype X] (s : Set X) [DecidablePred (· ∈ s)] :
    fraction s = 𝔼 x, if x ∈ s then (1 : ℝ) else 0 := by
  rw [fraction, Fintype.expect_eq_sum_div_card, sum_boole, Nat.card_eq_fintype_card,
    Set.ncard_eq_toFinset_card']
  rw [show ({x | x ∈ s} : Finset _) = s.toFinset by ext; simp]

lemma range_ncard_le [Finite ι] (f : ι → X) : (Set.range f).ncard ≤ Nat.card ι := by
  simpa using Set.ncard_image_le (s := Set.univ) (f := f) (Set.finite_univ)

end Fraction

section Occupancy

variable {ι : Type*}

lemma expect_pi_prod [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (f : ∀ i, S i → ℝ) :
    𝔼 s : (i : ι) → S i, ∏ i, f i (s i) = ∏ i, 𝔼 r, f i r := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]

/-- If each of the independent events has probability ≤ θ, their union costs
a factor at most 1−θ over the union bound, up to an error order θ².
Indeed, while its probability is ≤ 2θ this estimate is trivial. -/
lemma union_bound_discount_aux {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (p : ι → ℝ) (h0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ θ) (s : Finset ι) :
    let o := 1 - ∏ i ∈ s, (1 - p i)
    let a := ∑ i ∈ s, p i
    0 ≤ o ∧ o ≤ a ∧ o ≤ (1 - θ) * a + 2 * θ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; positivity
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    generalize ∏ j ∈ s, (1 - p j) = b at *
    generalize ∑ j ∈ s, p j = a at *
    have hgain : p i * b ≤ p i := mul_le_of_le_one_right (h0 i) (sub_nonneg.mp ih.1)
    intro o _
    have hsimple : o ≤ p i + a := by unfold o; linarith only [ih.2.1, hgain]
    refine ⟨?_, hsimple, ?_⟩
    · unfold o
      nlinarith only [ih.1, h0 i, (hp i).trans h1]
    · by_cases h : b ≤ 1 - θ
      · unfold o
        linarith only [ih.2.2, mul_le_mul_of_nonneg_left h (h0 i)]
      · have ho : o ≤ 2 * θ := by unfold o; linarith only [h, hgain, hp i]
        linarith only [mul_le_mul_of_nonneg_left hsimple (sub_nonneg.mpr h1),
          mul_le_mul_of_nonneg_left ho hθ]

variable [Fintype ι] [DecidableEq ι] {S : Type*} [Fintype S] [Nonempty S]

lemma union_bound_discount {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (P : ι → S → Prop) [DecidableRel P]
    (hp : ∀ i, (𝔼 r, if P i r then (1 : ℝ) else 0) ≤ θ) :
    (𝔼 s : ι → S, if ∃ i, P i (s i) then (1 : ℝ) else 0) ≤
      (1 - θ) * (∑ i, 𝔼 r, if P i r then (1 : ℝ) else 0) + 2 * θ ^ 2 := by
  refine le_trans ?_ (union_bound_discount_aux hθ h1 _
    (fun _ ↦ expect_nonneg fun _ _ ↦ by split <;> norm_num) hp univ).2.2
  have hc (i) : 1 - (𝔼 r, if P i r then (1 : ℝ) else 0) =
      𝔼 r, if ¬ P i r then (1 : ℝ) else 0 := by
    conv => lhs; lhs; rw [← Fintype.expect_const (ι := S) (1 : ℝ)]
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun _ _ ↦ ?_
    split_ifs <;> norm_num
  simp_rw [hc]
  rw [← expect_pi_prod]
  apply le_sub_iff_add_le.mpr
  rw [← expect_add_distrib]
  apply expect_le univ_nonempty
  intro s _
  rw [prod_boole]
  simp only [mem_univ, true_implies]
  simp only [← not_exists]
  split_ifs <;> norm_num

/-- Occupancy bound. Throw balls independently, each landing in each bin
with probability ≤ θ. -/
lemma occupancy {X : Type*} [Finite X] [Nonempty X] [DecidableEq X]
    {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1) (f : ι → S → X)
    (hp : ∀ x i, (𝔼 r, if f i r = x then (1 : ℝ) else 0) ≤ θ) :
    (𝔼 s : ι → S, fraction (Set.range fun i ↦ f i (s i))) ≤
      (1 - θ) * (Nat.card ι / (Nat.card X : ℝ)) + 2 * θ ^ 2 := by
  classical
  let := Fintype.ofFinite X
  simp_rw [fraction_eq_expect]
  rw [expect_comm]
  refine (expect_le_expect fun x _ ↦ union_bound_discount hθ h1
    (fun i r ↦ f i r = x) (hp x)).trans ?_
  have he (i) : (𝔼 x, 𝔼 r, if f i r = x then (1 : ℝ) else 0) = 1 / Nat.card X := by
    rw [expect_comm]
    simp_rw [Fintype.expect_eq_sum_div_card (ι := X), sum_ite_eq]
    simp [Nat.card_eq_fintype_card]
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_sum_comm]
  simp_rw [he, sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, mul_one_div]
  exact le_rfl

end Occupancy

section Prime

variable {B X : Type*} [AddCommGroup B] [AddCommGroup X]
variable (π : B →+ X)

/-- A map on labels can move an element of the kernel out of the kernel. -/
def Moves (g : B →+ B) : Prop := ∃ b, π b = 0 ∧ π (g b) ≠ 0

lemma Moves.bin_count [Finite X] {q : ℕ} (hq : q.Prime) (hk : ∀ x : X, q • x = 0)
    {g : B →+ B} (hm : Moves π g) : q ≤ Nat.card X := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨b, -, hb⟩ := hm
  exact (addOrderOf_eq_prime (hk _) hb).ge.trans addOrderOf_le_card

/-- At a prime where the kernel moves, randomization within a coset of the
kernel gives a diffuse distribution after conjugating. -/
lemma diffuse [Fintype π.ker] [DecidableEq X] {q : ℕ} (hq : q.Prime)
    (hk : ∀ x : X, q • x = 0) {g : B →+ B} (hm : Moves π g) (b : B) (x : X) :
    (𝔼 s : π.ker, if π (g (b + s)) = x then (1 : ℝ) else 0) ≤ 1 / q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨e, he, hm⟩ := hm
  let t : π.ker := ⟨e, he⟩
  let I (s : π.ker) : ℝ := if π (g (b + s)) = x then 1 else 0
  apply (le_div_iff₀' (by exact_mod_cast hq.pos)).mpr
  have hi (a : ℕ) : (𝔼 s, I (s + a • t)) = 𝔼 s, I s :=
    Fintype.expect_equiv (Equiv.addRight (a • t)) _ _ fun _ ↦ rfl
  calc
    (q : ℝ) * (𝔼 s, I s) = 𝔼 s, ∑ a ∈ range q, I (s + a • t) := by
      rw [expect_sum_comm]
      simp_rw [hi]
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 1 := by
      apply expect_le univ_nonempty
      intro s _
      unfold I
      rw [sum_ite_zero]
      · split <;> norm_num
      intro a ha a' ha' h h'
      have hx := h.trans h'.symm
      change π (g (b + (s + a • e))) = π (g (b + (s + a' • e))) at hx
      simp only [map_add, map_nsmul, add_right_inj] at hx
      have ho := addOrderOf_eq_prime (hk _) hm
      exact nsmul_injOn_Iio_addOrderOf (by simpa [ho] using ha) (by simpa [ho] using ha') hx

variable [Finite B] [Finite X] {G : Type*} [Group G] [Fintype G]

lemma exists_section {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (ρ : G → B →+ B) (hmul : ∀ g h b, ρ (g * h) b = ρ g (ρ h b))
    {q : ℕ} (hq : q.Prime) (hl : 1 / (q : ℝ) ≤ θ)
    (hk : ∀ x : X, q • x = 0) (hm : ∃ g, Moves π (ρ g))
    {U : Set X} (hlift : U ⊆ Set.range π) :
    ∃ s : U → B, (∀ x, π (s x) = x) ∧
      (𝔼 g, fraction (Set.range fun x ↦ π (ρ g (s x)))) ≤
      (1 - θ / 2) * fraction U + θ ^ 2 := by
  classical
  let := Fintype.ofFinite π.ker
  let := Fintype.ofFinite U
  choose b hb using show ∀ x : U, ∃ v, π v = x from fun x ↦ hlift x.prop
  let f (g : G) (x : U) (e : π.ker) := π (ρ g (b x + e))
  let score (g : G) := 𝔼 s : U → π.ker, fraction (Set.range fun x ↦ f g x (s x))
  have score_le (g) : score g ≤ fraction U := by
    apply expect_le univ_nonempty
    intro s _
    unfold fraction
    rw [← Nat.card_coe_set_eq U]
    exact div_le_div_of_nonneg_right (by exact_mod_cast range_ncard_le _) (by positivity)
  have score_good (g) (hg : Moves π (ρ g)) :
      score g ≤ (1 - θ) * fraction U + 2 * θ ^ 2 := by
    unfold fraction
    rw [← Nat.card_coe_set_eq U]
    apply occupancy hθ h1
    intro x i
    exact (diffuse π hq hk hg (b i) x).trans hl
  obtain ⟨g₀, v, hv, hg₀⟩ := hm
  have total : (𝔼 g, score g) ≤ (1 - θ / 2) * fraction U + θ ^ 2 := by
    have h : (𝔼 g, (score g + score (g₀ * g⁻¹))) ≤
        (1 - θ) * fraction U + 2 * θ ^ 2 + fraction U := by
      apply expect_le univ_nonempty
      intro g _
      by_cases hg : π (ρ g v) = 0
      · rw [add_comm]
        refine add_le_add (score_good _ ⟨ρ g v, hg, ?_⟩) (score_le _)
        rwa [← hmul, inv_mul_cancel_right]
      · exact add_le_add (score_good _ ⟨v, hv, hg⟩) (score_le _)
    have hbij : (𝔼 g, score (g₀ * g⁻¹)) = 𝔼 g, score g :=
      Fintype.expect_equiv ((Equiv.inv G).trans (Equiv.mulLeft g₀)) _ _ fun _ ↦ rfl
    rw [expect_add_distrib, hbij] at h
    linarith only [h]
  unfold score at total
  rw [expect_comm] at total
  obtain ⟨s, _, hs⟩ := exists_le_of_expect_le univ_nonempty total
  refine ⟨fun x ↦ b x + s x, fun x ↦ ?_, hs⟩
  rw [map_add, hb, (s x).prop, add_zero]

end Prime

section Labels

variable {B X G I : Type*} [AddCommGroup B] [AddCommGroup X]

/-- Fraction of occupied bins. -/
def load (π : B →+ X) (y : I → B) := fraction (Set.range (π ∘ y))

variable [Group G] [Fintype G] [Finite B] [Finite X]

/-- Resetting labels at one prime. Merges all labels occupying each bin,
with control on how many bins will be occupied on average after a conjugation. -/
lemma local_reset (π : B →+ X)
    {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (ρ : G → B →+ B) (hmul : ∀ g h b, ρ (g * h) b = ρ g (ρ h b))
    {q : ℕ} (hq : q.Prime) (hl : 1 / (q : ℝ) ≤ θ)
    (hk : ∀ x : X, q • x = 0) (hm : ∃ g, Moves π (ρ g))
    (y : I → B) :
    ∃ z : I → B,
      (∀ i, π (z i) = π (y i)) ∧
      (Set.range z).ncard ≤ (Set.range (π ∘ y)).ncard ∧
      (∀ g, load π (ρ g ∘ z) ≤ load π y) ∧
      (𝔼 g, load π (ρ g ∘ z)) ≤ (1 - θ / 2) * load π y + θ ^ 2 := by
  obtain ⟨s, hs, he⟩ := exists_section π hθ h1 ρ hmul hq hl hk hm
    (Set.range_comp_subset_range y _)
  let t := Set.rangeFactorization (π ∘ y)
  refine ⟨s ∘ t, fun i ↦ hs (t i), ?_, ?_, ?_⟩
  · rw [Set.rangeFactorization_surjective.range_comp, ← Nat.card_coe_set_eq (Set.range (π ∘ y))]
    exact range_ncard_le _
  · intro g
    unfold load fraction
    rw [← comp_assoc, ← comp_assoc, Set.rangeFactorization_surjective.range_comp,
      ← Nat.card_coe_set_eq (Set.range (π ∘ y))]
    exact div_le_div_of_nonneg_right (by exact_mod_cast range_ncard_le _) (by positivity)
  · unfold load
    simp_rw [← comp_assoc, t, Set.rangeFactorization_surjective.range_comp]
    exact he

end Labels

section Potential

lemma often_improves {G : Type*} [Fintype G] [Nonempty G]
    {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    {a : ℝ} (ha : a ≤ 1) (a' : G → ℝ) (h0 : ∀ g, 0 ≤ a' g) (hd : ∀ g, a' g ≤ a)
    (he : (𝔼 g, a' g) ≤ (1 - θ / 2) * a + θ ^ 2) :
    θ ^ 2 ≤ fraction {g | a' g ≤ max (32 * θ) (a - θ ^ 2)} := by
  classical
  rw [fraction_eq_expect]
  simp only [Set.mem_ofPred_eq]
  by_cases hs : a ≤ 32 * θ
  · apply le_expect univ_nonempty
    intro g _
    rw [ite_eq_left (le_max_of_le_left ((hd g).trans hs))]
    nlinarith only [hθ, h1]
  have h : a - θ ^ 2 ≤ 𝔼 g, (a' g + if a' g ≤ max (32 * θ) (a - θ ^ 2) then 1 else 0) := by
    apply le_expect univ_nonempty
    intro g _
    split
    · linarith only [ha, h0 g, sq_nonneg θ]
    · rename_i hh
      rw [add_zero]
      exact (le_max_right ..).trans (not_le.mp hh).le
  rw [expect_add_distrib] at h
  linarith only [he, h, mul_le_mul_of_nonneg_left (not_le.mp hs).le hθ, sq_nonneg θ]

variable {J I : Type*} {B X : J → Type*}
variable [Fintype J] [Nonempty J]
variable [∀ j, AddCommGroup (B j)] [∀ j, AddCommGroup (X j)]
variable [∀ j, Finite (B j)] [∀ j, Finite (X j)]

/-- The mean fraction occupied, as a potential. -/
def potential (π : ∀ j, B j →+ X j) (y : ∀ j, I → B j) : ℝ :=
  𝔼 j, load (π j) (y j)

omit [Nonempty J] [∀ j, Finite (B j)] [∀ j, Finite (X j)] in
lemma potential_nonneg (π : ∀ j, B j →+ X j) (y : ∀ j, I → B j) :
    0 ≤ potential π y := expect_nonneg fun _ _ ↦ fraction_nonneg _

omit [∀ j, Finite (B j)] in
lemma potential_le_one (π : ∀ j, B j →+ X j) (y : ∀ j, I → B j) :
    potential π y ≤ 1 := expect_le univ_nonempty fun _ _ ↦ fraction_le_one _

/-- The reset strategy with conjugation group G (we use a finite quotient). -/
lemma reset {G : Type*} [Group G] [Finite G]
    (π : ∀ j, B j →+ X j)
    {θ : ℝ} (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (ρ : ∀ j, G → B j →+ B j)
    (hmul : ∀ j g h b, ρ j (g * h) b = ρ j g (ρ j h b))
    (q : J → ℕ) (hq : ∀ j, (q j).Prime) (hl : ∀ j, 1 / (q j : ℝ) ≤ θ)
    (hk : ∀ j (x : X j), q j • x = 0)
    (hm : ∀ j, ∃ g, Moves (π j) (ρ j g))
    (y : ∀ j, I → B j) :
    ∃ z : ∀ j, I → B j,
      (∀ j i, π j (z j i) = π j (y j i)) ∧
      (∀ j, (Set.range (z j)).ncard ≤ (Set.range (π j ∘ y j)).ncard) ∧
      θ ^ 2 ≤ fraction {g | potential π (fun j ↦ ρ j g ∘ z j)
        ≤ max (32 * θ) (potential π y - θ ^ 2)} := by
  let := Fintype.ofFinite G
  choose z hz hz' hd he using fun j ↦
    local_reset (π j) hθ h1 (ρ j) (hmul j) (hq j) (hl j) (hk j) (hm j) (y j)
  refine ⟨z, hz, hz', often_improves hθ h1 (potential_le_one π y) _
    (fun _ ↦ potential_nonneg _ _) (fun g ↦ expect_le_expect fun j _ ↦ hd j g) ?_⟩
  unfold potential
  rw [expect_comm]
  refine (expect_le_expect fun j _ ↦ he j).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]

end Potential

section Estimation

-- We take u=T^D primes between u and u^3. No precise prime asymptotic needed.
private lemma prime_count (u : ℕ) (hu : 100 ≤ u) :
    2 * u ≤ Nat.primeCounting (u ^ 3) := by
  have h : (100 : ℝ) ≤ u := by exact_mod_cast hu
  have hu' : (1 : ℝ) < u := by linarith
  have hv : (1 : ℝ) < (u : ℝ) ^ 3 := one_lt_pow₀ hu' (by decide)
  have : (2 : ℝ) * u ≤ (Nat.primeCounting (u ^ 3) : ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge (u ^ 3))
    rw [Nat.cast_pow]
    apply (le_div_iff₀ (Real.log_pos hv)).mpr
    rw [Real.log_pow]
    have hlarge : (u : ℝ) ^ 3 + 1 ≤ (u : ℝ) ^ 4 := by
      rw [pow_succ _ 3]
      nlinarith only [hv, h]
    have hlog := Real.log_le_log (by positivity) hlarge
    rw [Real.log_pow] at hlog
    push_cast at *
    linarith only [
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num))
        (show 0 ≤ (u : ℝ) ^ 3 by positivity),
      mul_le_mul_of_nonneg_left h (sq_nonneg (u : ℝ)),
      hlog,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (x := (u : ℝ)) (by linarith))
        (show 0 ≤ 6 * (u : ℝ) + 4 by positivity),
      sq_nonneg (u : ℝ), h]
  exact_mod_cast this

lemma exists_primes (u : ℕ) (hu : 100 ≤ u) :
    ∃ q : Fin u → ℕ, Injective q ∧ (∀ j, (q j).Prime) ∧
      (∀ j, u ≤ q j) ∧ (∀ j, q j ≤ u ^ 3) := by
  let S := Nat.primesLE (u ^ 3)
  have hcard : 2 * u ≤ #S := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact prime_count u hu
  have hm : u ≤ #(S \ range u) := by
    have h := card_le_card_sdiff_add_card (s := S) (t := range u)
    rw [card_range] at h
    omega
  obtain ⟨f⟩ : Nonempty (Fin u ↪ (S \ range u : Finset ℕ)) :=
    Embedding.nonempty_of_card_le (by simpa)
  have hmem (j : Fin u) :
      ((f j).val ≤ u ^ 3 ∧ (f j).val.Prime) ∧ u ≤ (f j).val := by
    have h := mem_sdiff.mp (f j).prop
    exact ⟨Nat.mem_primesLE.mp h.1, not_lt.mp (mt mem_range.mpr h.2)⟩
  exact ⟨fun j ↦ (f j).val, Subtype.val_injective.comp f.injective,
    fun j ↦ (hmem j).1.2, fun j ↦ (hmem j).2, fun j ↦ (hmem j).1.1⟩

variable {J : Type*} [Fintype J] [Nonempty J]

private lemma prod_le_one_of_expect (f : J → ℝ) (hf : ∀ j, 0 ≤ f j)
    (he : (𝔼 j, f j) ≤ 1) : (∏ j, f j) ≤ 1 := by
  have h := Real.geom_mean_le_arith_mean univ (fun _ ↦ 1) f (by simp)
    (by simpa using Fintype.card_pos (α := J))
    (fun _ _ ↦ hf _)
  simp only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul,
    ← Fintype.expect_eq_sum_div_card] at h
  by_contra! hc
  exact (Real.one_lt_rpow hc (by positivity)).not_ge (h.trans he)

private lemma discount {T D b : ℕ} (hT : ((2 : ℝ) ^ b * 32) ^ 2 ≤ T)
    {η : ℝ} (hη : 0 ≤ η) (he : (6 : ℝ) * D * b * η ≤ 1)
    {n : ℝ} (hn : 0 ≤ n) (hn' : n ≤ (((T : ℝ) ^ D) ^ 3) ^ b) :
    (2 : ℝ) ^ b * n ^ η ≤ T / 32 := by
  have h1 : (1 : ℝ) ≤ T :=
    le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (by norm_num))) hT
  have hd : n ^ η ≤ Real.sqrt T := by
    refine (Real.rpow_le_rpow hn hn' hη).trans ?_
    rw [Real.sqrt_eq_rpow, ← pow_mul, ← pow_mul,
      ← Real.rpow_natCast_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le h1
    push_cast
    linarith only [he]
  rw [le_div_iff₀ (by norm_num), mul_right_comm]
  exact (mul_le_mul (Real.le_sqrt_of_sq_le hT) hd (by positivity)
    (by positivity)).trans_eq (Real.mul_self_sqrt (by positivity))

/-- Multiplying occupied bin counts, allowing also a factor ≈ the size of
the auxiliary torsion group. We get a power saving as in `eq:D-saving`. -/
lemma saving {T D b : ℕ} (hT : ((2 : ℝ) ^ b * 32) ^ 2 ≤ T)
    {η : ℝ} (hη : 0 ≤ η) (he : (6 : ℝ) * D * b * η ≤ 1)
    (n a : J → ℕ)
    (h0 : ∀ j, 0 < n j)
    (hn : ∀ j, n j ≤ ((T ^ D) ^ 3) ^ b)
    (ha : (𝔼 j, (a j : ℝ) / n j) ≤ 32 / T) :
    ((((2 ^ (Fintype.card J)) ^ b * ∏ j, a j : ℕ) : ℝ)) ≤
      ((∏ j, n j : ℕ) : ℝ) ^ (1 - η) := by
  push_cast
  rw [pow_right_comm, ← card_univ, ← prod_const, ← prod_mul_distrib,
    ← Real.finsetProd_rpow _ _ (by intros; positivity)]
  have hpos (j) : (0 : ℝ) < n j := by exact_mod_cast h0 j
  rw [← div_le_one (prod_pos (by intro j _; exact Real.rpow_pos_of_pos (hpos j) _)),
    ← prod_div_distrib]
  apply prod_le_one_of_expect _ (by intro; positivity)
  have htp : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  calc
    _ ≤ 𝔼 j, (T / 32 : ℝ) * (a j / (n j : ℝ)) := by
      apply expect_le_expect
      intro j _
      rw [Real.rpow_sub (hpos j), Real.rpow_one, div_div_eq_mul_div,
        mul_right_comm, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (discount hT hη he (hpos j).le
        (by exact_mod_cast hn j)) (by positivity)
    _ ≤ 1 := by
      rw [← mul_expect]
      refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq ?_
      rw [div_mul_div_cancel₀ (by norm_num), div_self htp.ne']

end Estimation
end OAI.NumberTheory.Transcendence.MumfordTate.D
