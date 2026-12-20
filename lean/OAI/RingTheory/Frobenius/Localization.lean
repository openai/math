module

public import OAI.RingTheory.Frobenius.PBasis
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Localization of p-bases

We give elementary localization criteria for `IsPIndependent` and `IsPSpanning`.
Consequently p-bases localize and can be tested locally. Moreover, when Frobenius is finite,
p-spanning over a localization yields a *uniform* denominator for p-expansions.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius

variable {ι R : Type*} [Finite ι] [CommRing R] {p : ℕ} [NeZero p]

section

variable (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]

private lemma exists_pth_eq {r s : R} (h : algebraMap R S r = algebraMap R S s) :
    ∃ m : M, (m : R) ^ p * r = (m : R) ^ p * s := by
  obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists M S).mp h
  refine ⟨m, ?_⟩
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rw [pow_succ, mul_assoc, hm, mul_assoc]

omit [NeZero p] in
private lemma clear_two (c d : (ι → Fin p) → S) :
    ∃ m : M, ∃ c' d' : (ι → Fin p) → R,
      (fun e ↦ algebraMap R S (c' e)) = algebraMap R S m • c ∧
      (fun e ↦ algebraMap R S (d' e)) = algebraMap R S m • d := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite M
    (fun t : Bool × (ι → Fin p) ↦ (if t.1 then c else d) t.2)
  choose b hb using hm
  refine ⟨m, fun e ↦ b (true, e), fun e ↦ b (false, e), ?_, ?_⟩
  · funext e
    rw [hb, Algebra.smul_def]
    rfl
  · funext e
    rw [hb, Algebra.smul_def]
    rfl

lemma isPIndependent_localization_iff (x : ι → R) :
    IsPIndependent p (fun i ↦ algebraMap R S (x i)) ↔
      ∀ c d, pSum p x c = pSum p x d →
        ∀ e, ∃ m : M, (m : R) * c e = (m : R) * d e := by
  constructor
  · intro h c d he e
    have h' := congrArg (algebraMap R S) he
    rw [map_pSum, map_pSum] at h'
    exact (IsLocalization.eq_iff_exists M S).mp (congrFun (h h') e)
  intro h c d he
  obtain ⟨m, c', d', hc, hd⟩ := clear_two M S c d
  obtain ⟨n, hn⟩ := exists_pth_eq (p := p) M S (r := pSum p x c') (s := pSum p x d') (by
    rw [map_pSum, map_pSum, hc, hd, pSum_smul, pSum_smul, he])
  rw [← pSum_smul, ← pSum_smul] at hn
  funext e
  have he' := (IsLocalization.eq_iff_exists M S).mpr (h _ _ hn e)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul] at he'
  have he'' := (IsLocalization.map_units S n).mul_right_inj.mp he'
  apply (IsLocalization.map_units S m).mul_right_inj.mp
  exact (congrFun hc e).symm.trans (he''.trans (congrFun hd e))

include M

lemma IsPIndependent.localization {x : ι → R} (h : IsPIndependent p x) :
    IsPIndependent p (fun i ↦ algebraMap R S (x i)) := by
  rw [isPIndependent_localization_iff M S]
  intro c d he e
  exact ⟨1, by rw [h he]⟩

private lemma exists_pth_lift (s : S) :
    ∃ m : M, ∃ r : R, algebraMap R S r = (algebraMap R S m) ^ p * s := by
  obtain ⟨⟨r, m⟩, h⟩ := IsLocalization.surj M s
  change s * algebraMap R S m = algebraMap R S r at h
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k =>
    exact ⟨m, (m : R) ^ k * r, by rw [map_mul, map_pow, ← h, mul_comm s, pow_succ, mul_assoc]⟩

lemma mem_range_pSum_localization_iff (x : ι → R) (r : R) :
    algebraMap R S r ∈ Set.range (pSum p (fun i ↦ algebraMap R S (x i))) ↔
      ∃ m : M, ∃ c, pSum p x c = (m : R) ^ p * r := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨m, c', _, hc', _⟩ := clear_two M S c c
    obtain ⟨n, hn⟩ := exists_pth_eq (p := p) M S (r := pSum p x c') (s := (m : R) ^ p * r)
      (by rw [map_pSum, hc', pSum_smul, hc, map_mul, map_pow])
    rw [← pSum_smul, ← mul_assoc, ← mul_pow] at hn
    exact ⟨n * m, _, hn⟩
  · rintro ⟨m, c, hc⟩
    obtain ⟨u, hu⟩ := (IsLocalization.map_units S m).exists_left_inv
    refine ⟨u • (fun e ↦ algebraMap R S (c e)), ?_⟩
    rw [pSum_smul, ← map_pSum, hc, map_mul, map_pow, ← mul_assoc, ← mul_pow, hu]
    simp

lemma isPSpanning_localization_iff (x : ι → R) :
    IsPSpanning p (fun i ↦ algebraMap R S (x i)) ↔
      ∀ r : R, ∃ m : M, ∃ c, pSum p x c = (m : R) ^ p * r := by
  simp_rw [← mem_range_pSum_localization_iff M S]
  constructor
  · exact fun h r ↦ h _
  · intro h s
    obtain ⟨m, r, hr⟩ := exists_pth_lift (p := p) M S s
    obtain ⟨c, hc⟩ := h r
    obtain ⟨u, hu⟩ := (IsLocalization.map_units S m).exists_left_inv
    exact ⟨u • c, by rw [pSum_smul, hc, hr, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]⟩

lemma IsPSpanning.localization {x : ι → R} (h : IsPSpanning p x) :
    IsPSpanning p (fun i ↦ algebraMap R S (x i)) := by
  rw [isPSpanning_localization_iff M S]
  exact fun r ↦ ⟨1, h _⟩

lemma IsPBasis.localization {x : ι → R} (h : IsPBasis p x) :
    IsPBasis p (fun i ↦ algebraMap R S (x i)) :=
  ⟨h.independent.localization M S, h.spanning.localization M S⟩

end

/-! ## Local-global -/

private lemma holds_of_local (P : R → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hmul : ∀ a b, P b → P (a * b))
    (hloc : ∀ J : Ideal R, [J.IsMaximal] → ∃ m : J.primeCompl, P m) : P 1 := by
  let I : Ideal R :=
    { carrier := {m | P m}
      zero_mem' := h0
      add_mem' := fun ha hb ↦ hadd _ _ ha hb
      smul_mem' := hmul }
  change 1 ∈ I
  by_contra h
  obtain ⟨J, hj, hle⟩ := Ideal.exists_le_maximal I (by rintro e; exact h (e ▸ Submodule.mem_top))
  obtain ⟨m, hm⟩ := hloc J
  exact m.property (hle hm)

lemma IsPIndependent.of_localization_maximal {x : ι → R}
    (h : ∀ J : Ideal R, [J.IsMaximal] →
      IsPIndependent p (fun i ↦ algebraMap R (Localization.AtPrime J) (x i))) :
    IsPIndependent p x := by
  intro c d he
  funext e
  suffices 1 * c e = 1 * d e by simpa
  refine holds_of_local (fun m ↦ m * c e = m * d e) (by simp) ?_ ?_ ?_
  · intro a b ha hb
    rw [add_mul, add_mul, ha, hb]
  · intro a b hb
    rw [mul_assoc, mul_assoc, hb]
  · intro J hJ
    exact (isPIndependent_localization_iff J.primeCompl (Localization.AtPrime J) x).mp
      (h J) _ _ he e

lemma IsPSpanning.of_localization_maximal [IsFrobeniusExponent R p] {x : ι → R}
    (h : ∀ J : Ideal R, [J.IsMaximal] →
      IsPSpanning p (fun i ↦ algebraMap R (Localization.AtPrime J) (x i))) :
    IsPSpanning p x := by
  intro r
  suffices ∃ c, pSum p x c = 1 ^ p * r by simpa
  refine holds_of_local (fun m ↦ ∃ c, pSum p x c = m ^ p * r) ?_ ?_ ?_ ?_
  · exact ⟨0, by rw [pSum_zero, zero_pow (NeZero.ne p), zero_mul]⟩
  · rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, by rw [pSum_add, hc, hd, IsFrobeniusExponent.add_pow, add_mul]⟩
  · rintro a b ⟨c, hc⟩
    exact ⟨a • c, by rw [pSum_smul, hc, mul_pow, mul_assoc]⟩
  · intro J hJ
    exact (isPSpanning_localization_iff J.primeCompl (Localization.AtPrime J) x).mp (h J) r

lemma IsPBasis.of_localization_maximal [IsFrobeniusExponent R p] {x : ι → R}
    (h : ∀ J : Ideal R, [J.IsMaximal] →
      IsPBasis p (fun i ↦ algebraMap R (Localization.AtPrime J) (x i))) :
    IsPBasis p x :=
  ⟨IsPIndependent.of_localization_maximal (fun J _ ↦ (h J).independent),
    IsPSpanning.of_localization_maximal (fun J _ ↦ (h J).spanning)⟩

/-! ## A uniform denominator -/

private lemma finite_span {S : Type*} [CommRing S] (f : R →+* S) (hf : f.Finite) :
    ∃ n, ∃ s : Fin n → S, ∀ y : S, ∃ a : Fin n → R, ∑ i, f (a i) * s i = y := by
  let := f.toAlgebra
  have : Module.Finite R S := hf
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  exact ⟨n, s, fun y ↦ (Submodule.mem_span_range_iff_exists_fun R (x := y) (v := s)).mp
    (hs ▸ Submodule.mem_top)⟩

variable [IsFrobeniusExponent R p] {x : ι → R}

/-- A uniform denominator if Frobenius is finite and the tuple p-spans on localization. -/
lemma exists_pSum_denominator (M : Submonoid R) (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization M S] (hf : (frobeniusPower R p).Finite)
    (hx : IsPSpanning p (fun i ↦ algebraMap R S (x i))) :
    ∃ m : M, ∀ r : R, ∃ c, pSum p x c = (m : R) ^ p * r := by
  obtain ⟨n, s, hs⟩ := finite_span _ hf
  simp only [frobeniusPower_apply] at hs
  choose den c hc using (fun i ↦ (isPSpanning_localization_iff M S x).mp hx (s i))
  let m := ∏ i, den i
  have h i : ∃ d, pSum p x d = (m : R) ^ p * s i := by
    have : den i ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨u, hu⟩ := this
    rw [mul_comm] at hu
    exact ⟨(u : R) • c i, by rw [pSum_smul, hc, hu, Submonoid.coe_mul, mul_pow, mul_assoc]⟩
  choose d hd using h
  refine ⟨m, fun r ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hs r
  refine ⟨∑ i, a i • d i, ?_⟩
  rw [pSum_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [pSum_smul, hd, mul_left_comm])

end OAI.RingTheory.Frobenius
