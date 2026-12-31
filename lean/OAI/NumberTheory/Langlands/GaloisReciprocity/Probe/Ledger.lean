module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Clearing
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract.RefractSpectrum
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse

/-!
# Booking finite costs

Normalize away both the mask index and factor 2, but don't divide by mass yet.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open Refract

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

@[expose] public section

/-- The compact parameter Euler assignment is compatible with finite ports. -/
structure Reads (D : Param K → EulerData ℚ) (L : ∀ q, Port K q) : Prop where
  roots (P) (q) : (D P).roots (FinPlace.ratEquiv.symm q) = (P.comp (L q).loc).eulerRoots
  conductor (P : Param K) : HasSum (fun q : Nat.Primes => Real.log q.val * (P.comp (L q).loc).artin)
    (Real.log (D P).conductor)

variable {S : OpenSubgroup (AbsGal ℚ)}

def debit (L : ∀ q, Port K q) (Θ : K → ℝ) (m : Modulation S)
    (q : Nat.Primes) : ℝ :=
  Real.log q.val * (S.toSubgroup.index * Refract.cond (Θ ∘ (L q).loc) - m.bill q)

def credit (L : ∀ q, Port K q) (Θ : K → ℝ) (m : Modulation S)
    (r : Nat.Primes × ℕ+) : ℝ :=
  S.toSubgroup.index * (weight m.toPulse r.1 r.2 * beta (Θ ∘ (L r.1).loc) r.2)

/-- After accounting, mass times arch excess is bounded by net credits. -/
structure Receipt (L : ∀ q, Port K q) (Θ : K → ℝ) (m : Modulation S) (excess : ℝ) :
    Prop where
  visible (q) : Visible (Θ ∘ (L q).loc)
  totals : ∃ x y, HasSum (debit L Θ m) x ∧ HasSum (credit L Θ m) y ∧
    m.mass * excess + m.energy * x ≤ y

end

private abbrev Slots := Nat.Primes × ℕ+

private def address : Slots ≃ FinPlace ℚ × ℕ+ :=
  FinPlace.ratEquiv.symm.prodCongr (Equiv.refl _)

private lemma time_address (r : Slots) :
    primeTimeK (address r) = delay r.1 r.2 := by
  simp [address, primeTimeK, delay, FinPlace.logNorm]

open Set in
private lemma finite_delay (d : ℝ) : {r : Slots | delay r.1 r.2 ≤ d}.Finite := by
  let f (r : Slots) := (r.1.val, (r.2 : ℕ))
  have hf : Function.Injective f := fun _ _ h => Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  refine (((finite_Iic ⌈Real.exp d⌉₊).prod
    (finite_Iic ⌈d / Real.log 2⌉₊)).preimage hf.injOn).subset ?_
  rintro ⟨q,j⟩ (h : (j : ℕ) * Real.log q.val ≤ d)
  have hq : (2 : ℝ) ≤ q.val := by exact_mod_cast q.prop.two_le
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hle := Real.log_le_log (by norm_num) hq
  have bound {n : ℕ} {x : ℝ} (h : n ≤ x) : n ≤ ⌈x⌉₊ :=
    Nat.cast_le.mp (h.trans (Nat.le_ceil x))
  constructor
  · have : Real.log q.val ≤ d := (le_mul_of_one_le_left (hl.le.trans hle)
      (show (1 : ℝ) ≤ (j : ℕ) by exact_mod_cast j.pos)).trans h
    exact bound ((Real.log_le_iff_le_exp (by linarith)).mp this)
  · exact bound ((le_div_iff₀ hl).mpr
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans h))

private def primeTotal (E : EulerData ℚ) (p : Pulse) :=
  2 * (∑' v, E.primeTerm p.corr v).re

private lemma prime_hasSum (E : EulerData ℚ) {p : Pulse} (hp : p.Basic) :
    HasSum (fun r : Slots => weight p r.1 r.2 * (E.coeff (address r)).re) (primeTotal E p) := by
  have hs : Summable (E.primeTerm p.corr) := by
    apply address.summable_iff.mp
    apply summable_of_hasFiniteSupport
    refine (finite_delay p.D).subset (fun r (hn : E.primeTerm _ _ ≠ 0) => ?_)
    have : p.corr (delay r.1 r.2) ≠ 0 := by
      intro he
      exact hn (by rw [EulerData.primeTerm, time_address, he, mul_zero])
    exact (hp.support_corr this).2.le
  have he := (Complex.reCLM.hasSum (address.hasSum_iff.mpr hs.hasSum)).mul_left 2
  refine he.congr_fun (fun r => ?_)
  change _ = 2 * (E.primeTerm p.corr (address r)).re
  rw [EulerData.primeTerm, Complex.mul_re, p.corr_im, mul_zero, sub_zero,
    Complex.re_ofReal_mul, primeWeightK, time_address, weight]
  have hn : (address r).1.logNorm = Real.log r.1.val := by
    simp [address, FinPlace.logNorm]
  rw [hn]
  ring

private lemma half (E : EulerData ℚ) (p : Pulse) :
    2 * (-(E.half p.corr).re) =
      2 * tally E.shifts p.arch + p.energy * Real.log E.conductor - primeTotal E p := by
  have he (s : Multiset ℂ) : (s.map (fun μ => archDist μ p.corr)).sum.re =
      - tally s p.arch := by
    induction s using Multiset.induction with
    | empty => simp
    | cons μ s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih, tally_cons, Pulse.arch]
      ring
  rw [EulerData.half, Complex.add_re, he, Complex.sub_re, p.corr_zero,
    Complex.mul_re, primeTotal]
  simp
  ring

variable {D : Param K → EulerData ℚ} {L : ∀ q, Port K q}
  {S : OpenSubgroup (AbsGal ℚ)} {m : Modulation S}

private lemma bill_total (h : m.Basic) :
    HasSum (fun q : Nat.Primes => Real.log q.val * m.bill q) m.total := by
  let s := h.finite_bill.toFinset
  have hn : Function.support (fun q : Nat.Primes => Real.log q.val * m.bill q) ⊆ s :=
    fun q hq => h.finite_bill.mem_toFinset.mpr (fun e => hq (mul_eq_zero_of_right _ e))
  rw [Modulation.total, finsum_eq_sum_of_support_subset _ hn]
  exact hasSum_sum_of_ne_finset_zero fun q hq => by_contra fun h => hq (hn h)

namespace Reads

variable (hd : Reads D L) (hm : m.Basic)
    {I : Type} [Fintype I] {Θ : K → ℝ} {P : I → Param K} {a : I → ℝ}
    (he : ∀ (q) (x), (Θ ∘ (L q).loc) x =
      ∑ i, a i * (((P i).comp (L q).loc).char x).re)

include hd hm he

private lemma debit_sum :
    HasSum (debit L Θ m)
      (S.toSubgroup.index * (∑ i, a i * Real.log (D (P i)).conductor) - m.total) := by
  refine HasSum.congr_fun (HasSum.sub (HasSum.mul_left _
    (hasSum_sum (fun i _ => HasSum.mul_left _ (hd.conductor (P i))))) (bill_total hm))
    (fun q => ?_)
  rw [debit, cond_eq (he q), mul_sub, mul_left_comm (Real.log q.val), Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private lemma credit_sum :
    HasSum (credit L Θ m)
      (S.toSubgroup.index * ∑ i, a i * primeTotal (D (P i)) m.toPulse) := by
  refine HasSum.congr_fun (HasSum.mul_left _
    (hasSum_sum (fun i _ => HasSum.mul_left _ (prime_hasSum (D (P i)) hm.toBasic))))
    (fun r => ?_)
  rw [credit, beta_eq (he r.1), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, ← hd.roots]
  rfl

end Reads

private lemma half_sum {I : Type} [Fintype I] (E : I → EulerData ℚ) (a : I → ℝ) (p : Pulse) :
    2 * (∑ i, a i * (-((E i).half p.corr).re)) =
      (∑ i, a i * (2 * tally (E i).shifts p.arch)) +
      p.energy * (∑ i, a i * Real.log (E i).conductor) -
      (∑ i, a i * primeTotal (E i) p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, half]
  ring

public theorem Reads.receipt [MeasurableSpace K] [BorelSpace K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {d : ProbeData ι S}
    {P : d.I ⊕ d.J → Param (galMask K S)} (hd : Reads D L)
    (hm : m.Basic) {b} (hf : d.Floor P D m.toPulse b)
    {c} (hs : Spectrum D (d.theta P m) m.corr c) (hle : c ≤ m.budget d.k d.sharp) :
    Receipt L (d.theta P m) m (b - m.archRate d.k d.sharp) := by
  obtain ⟨I, inst, Q, a, ha, he, rfl⟩ := hs
  have he' (q) (x) : (d.theta P m ∘ (L q).loc) x =
      ∑ i, a i * (((Q i).comp (L q).loc).char x).re := by
    simp only [Param.char_comp]
    simpa only [Function.comp_apply, Complex.ofReal_re, Complex.re_sum,
      Complex.re_ofReal_mul] using congrArg Complex.re (he ((L q).loc x))
  refine ⟨fun q => visible (he' q) ha, _, _, hd.debit_sum hm he', hd.credit_sum hm he', ?_⟩
  have hi : 0 < S.toSubgroup.index := Nat.card_pos
  rw [Modulation.budget, le_div_iff₀ (by positivity), ← mul_assoc, mul_comm _ 2,
    half_sum] at hle
  have hf' := hf m hm rfl I Q a he
  linear_combination hle + hf'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
