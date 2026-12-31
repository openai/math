module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Swell
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Securities
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.FareLaw.LawAPI
import OAI.ArithmeticGeometry.Langlands.Marker.Basic

/-!
# Launch with all local permits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}
open LinearAlgebra.Langlands.MatrixTape Filter _root_.Finset
variable {ι : Type} [Fintype ι] {dims : ι → ℕ} {L : Type}
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]


namespace Launch

open ArithmeticGeometry.Langlands

/-- Portion of the slack per ledger tolerance unit. -/
def trim (m : Modulation S) (ε : ℝ) (p : Nat.Primes) :=
  m.slack ε p / (3 * logPrime p)

variable {ℓ k : ℕ} [Fact ℓ.Prime] {sharp : Bool}
  {m : Modulation S} {mark : S → Marker (Shape dims) L} {ε : ℝ} {A : ℝ}

section
variable (h : 0 < ε)
include h

lemma trim_pos (hm : m.toll p ≠ .ordinary 0) : 0 < trim m ε p := by
  rw [trim,m.slack_eq hm]
  exact div_pos h (mul_pos (by norm_num) (logP_pos p))

lemma trim_nonneg : 0 ≤ trim m ε p := by
  by_cases hm : m.toll p = .ordinary 0
  · rw [trim,m.slack_zero hm,zero_div]
  · exact (trim_pos h hm).le

end

lemma price {ℓ : ℕ} (m : Modulation S) (p : Nat.Primes) (k : ℕ) (sharp : Bool) (ε : ℝ) (g : S) :
    m.schedule ℓ k sharp ε p g / logPrime p =
      m.portion p g + (if p.val = ℓ then 2*halfCost p k sharp else 0) + 3*trim m ε p := by
  have := logP_pos p
  unfold Modulation.schedule halfCost trim logPrime
  split <;> field_simp
  ring

variable [Pricer] (hm : m.Good ℓ) (h : Probe.Marking.Valid mark m ℓ k sharp) (he : 0 < ε)
include hm h he



lemma ordinary [LExt.Theory p] {n} (ht : m.toll p = .ordinary n) (hne : p.val ≠ ℓ)
    (t : Clock) (B : ℕ) :
    Solvent p m (m.schedule ℓ k sharp ε p) (tags mark B) t F A := by
  refine ⟨0,trim m ε p,le_rfl,trim_nonneg he,fun g => ?_,
    Permit.dry ht (hm.ordinary _ _ ht) ?_ ?_⟩
  · rw [price,ite_eq_right hne]
  · intro α w hw g hg z
    exact congrArg (·.tag B) (h.ordinary p n ht hne α hw hg z)
  · exact fun hn => trim_pos he (by rw [ht];simpa)

variable [RentAPI]

lemma marked [LExt.Theory p] {M} (ht : m.toll p = .marked M) :
    ∀ᶠ R in atTop, ∀ᶠ F : GField in atTop, ∀ (t : Clock) (B : ℕ), t.R = R → t.η ≤ R⁻¹ →
      Solvent p m (m.schedule ℓ k sharp ε p) (tags mark B) t F A := by
  have o := hm.marked _ _ ht
  have ep : 0 < trim m ε p := trim_pos he (by rw [ht];simp)
  obtain ⟨s,hs,hse⟩ := shrink A ep
  filter_upwards [eventually_copy M.l hs] with R hr
  filter_upwards [eventually_contains M.N] with F hF
  intro t B he' hη
  refine ⟨0,trim m ε p,le_rfl,ep.le,fun g => by rw [price,ite_eq_right o.away],
    Permit.marked ht o ?_ (admits o.toBasic hF _) hs.le
      (by rw [mul_comm];exact hse ⟨hs.le,le_rfl⟩) ep ?_⟩
  · intro α
    have hα := h.marked p M ht o.split
    exact ⟨fun hw hw' g => congrArg (·.tag B) (hα.invar α hw hw' g),
      fun g hg => hα.extension α g hg B⟩
  · subst R
    exact fun hf => hr hf hη

variable [∀ p : Nat.Primes, LExt.Theory p]

lemma off :
    ∀ᶠ R in atTop, ∀ᶠ F : GField in atTop, ∀ (t : Clock) (B : ℕ), t.R = R → t.η ≤ R⁻¹ →
      ∀ p : Nat.Primes, p.val ≠ ℓ →
        Solvent p m (m.schedule ℓ k sharp ε p) (tags mark B) t F A := by
  have hs : {p | ∃ M, m.toll p = .marked M}.Finite :=
    (show {p | ¬m.toll p = .ordinary 0}.Finite from hm.cofinite).subset
      (by rintro p ⟨_,h⟩ h';rw [h] at h';cases h')
  filter_upwards [(eventually_all_finite hs).mpr (by
    rintro p ⟨M,hp⟩
    exact marked (A:=A) hm h he hp)] with R hr
  filter_upwards [(eventually_all_finite hs).mpr hr] with F hf
  intro t B hr hη p hp
  cases ht : m.toll p with
  | ordinary n => exact ordinary hm h he ht hp t B
  | marked M => exact hf p ⟨M,ht⟩ t B hr hη


theorem ready (hb : Baseline.Claim) (hg : Guarantees ℓ Venue.Physical) :
    FairBound m (m.schedule ℓ k sharp ε) mark := by
  let p : Nat.Primes := ⟨ℓ,Fact.out⟩
  have et : 0 < trim m ε p := trim_pos he fun hz =>
    ((hm.ordinary p 0 hz).zero rfl).2 rfl
  obtain ⟨A,hA⟩ := Range.exists hm.basic
  filter_upwards [off (A:=A) hm h he, eventually_gt_atTop 0] with R hoof hR
  intro B hB
  obtain ⟨η,hη,hir,hmv⟩ := swell (p:=p) hb hg hm h hB A hR et
  refine ⟨η,hη,?_⟩
  filter_upwards [hmv] with M hM
  intro F₀
  have hl : IsLocallyConstant (tags mark B) :=
    (Marker.isLocallyConstant_sig h.continuous_cold h.continuous_hot B).comp (·.toTag)
  obtain ⟨F₁,hf⟩ := eventually_atTop.1
    ((eventually_ge_atTop F₀).and (hoof.and
      ((eventually_readable hm.lc).and (eventually_readable hl))))
  filter_upwards [hM (shore F₁ p),eventually_ge_atTop R] with T ht ht'
  filter_upwards [ht,eventually_gt_atTop 0] with N ht hN
  obtain ⟨K,hk,hp⟩ := ht
  obtain ⟨F,hF,e⟩ := F₁.globalizeExt _ _ hk
  obtain ⟨hf,hoff,hb',ht'₀⟩ := hf F hF
  let t : Clock := ⟨R,η,M,T,N⟩
  have hu (g) : (tags mark B g).Unit := (h.valid g).unit B
  refine ⟨F,hf,checkout (t:=t) hm.basic hA hu hb' ht'₀ hN hR.le ht' ?_⟩
  intro q
  by_cases hq : q.val = ℓ
  · have heq : q = p := Subtype.ext hq
    subst q
    exact ⟨_,_,mul_nonneg (by norm_num) (halfCost_nonneg p k sharp),et.le,
      fun g => by rw [price,ite_eq_left hq],(show shore F p = K from e).symm ▸ hp⟩
  · exact hoff t B rfl hir q hq

end Launch

theorem fare_law [Pricer] [RentAPI] [∀ p : Nat.Primes, LExt.Theory p]
    (hb : Baseline.Claim) (hg : ∀ p [Fact (Nat.Prime p)], Guarantees p Venue.Physical) :
    FareLaw :=
  ⟨fun hm h _ he => Launch.ready hm h he hb (hg _)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
