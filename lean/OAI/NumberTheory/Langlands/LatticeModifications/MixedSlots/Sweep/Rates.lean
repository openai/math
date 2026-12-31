module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Lineup
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Schedule

/-!
# Combined quote budget for mixed sweeps

Choose a single schedule width high enough for all the caps in
the product as well as those in the individual blocks here (comparison via
total cap). Do `Crop`'s premium estimates with error exponent to allow aggregating.
This provides schedules for the weaves as well as for their tensor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Crop Finset Real _root_.Topology

/-- Bounds multiplicative/additive in the quote data. -/
structure Paid (q : Quote) (m : ℝ) : Prop where
  mass : 0 < m
  err : 0 ≤ q.e
  hi : 0 ≤ q.r
  ceiling : q.r ≤ exp q.e * m
  floor : q.e ≤ 1 → m ≤ exp q.e * q.p
  cap : 0 ≤ q.c

namespace Paid

lemma combine {ι : Type} {q : ι → Quote} {m : ι → ℝ} (h : ∀ i, Paid (q i) (m i))
    (s : Finset ι) :
    Paid (Quote.combine s q) (∏ i ∈ s, m i) where
  mass := prod_pos fun i _ => (h i).mass
  err := sum_nonneg fun i _ => (h i).err
  hi := prod_nonneg fun i _ => (h i).hi
  ceiling := by
    simp only [Quote.combine, exp_sum, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => (h i).hi) fun i _ => (h i).ceiling
  floor := by
    simp only [Quote.combine, exp_sum, ← prod_mul_distrib]
    intro he
    exact prod_le_prod₀ (fun i _ => (h i).mass.le) fun i hi =>
      (h i).floor ((single_le_sum (fun i _ => (h i).err) hi).trans he)
  cap := sum_nonneg fun i _ => (h i).cap

def budget (α ε : ℝ) := min (log 2) (min ε (1/2)*α/4)

lemma sweepQuote {q : Quote} {m W α ε : ℝ} (h : Paid q m) (ha : α ∈ Set.Ioc 0 (1/4))
    (he : q.e ≤ budget α ε) (hw : 8 * (1 + q.c) ≤ W) :
    SweepQuote q W m α ε := by
  have hm := h.mass
  have hnn := h.err
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp he
  have hs := h.floor (h₁.trans ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)))
  have hp : 0 < q.p := pos_of_mul_pos_right (hm.trans_le hs) (exp_pos _).le
  have hn : exp q.e ≤ 2 := (exp_le_exp.mpr h₁).trans_eq (exp_log (by norm_num))
  have big := h.ceiling.trans (mul_le_mul_of_nonneg_right hn hm.le)
  have small := hs.trans (mul_le_mul_of_nonneg_right hn hp.le)
  refine ⟨hm, ha.1, ?_, hw, ?_⟩
  · linear_combination small / 2 + 2 * m * ha.2
  · linear_combination 2 * q.e * big + 4 * m * h₂

lemma offer {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
    {j : LeafJob h} {W c : ℝ} (r : Ready j W) (hc : 0 ≤ c) :
    Paid (offered j c) j.mass := by
  let q := offered j c
  have nn : 0 ≤ q.e := (allowance_pos _).le
  refine ⟨j.mass_pos, nn, (premium_pos ..).le,
    mul_le_mul_of_nonneg_right
      ((add_comm 1 q.e).trans_le (add_one_le_exp _)) j.mass_pos.le, ?_,
    mul_nonneg hc j.aperture_nonneg⟩
  -- cf Crop job_cost
  intro he
  have h := (r.regime one_pos).tail_close
  change |q.p - j.mass| ≤ q.e / 2 * j.mass at h
  have hhalf : j.mass / 2 ≤ q.p := by
    change q.e ≤ 1 at he
    linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right he j.mass_pos.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp q.e)
    (le_trans (by positivity) hhalf))
  linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_left hhalf nn]

end Paid

variable {a : Trial w}
namespace Lineup
variable {i : a.I} (L : Lineup a i) (C : w.B → ℝ)

abbrev rate (b : w.B) := roll (L.jobs b) (C b)
abbrev mass := ∏ b, dueMass (L.jobs b)
abbrev quoteAll := Quote.combine univ (L.rate C)

structure Scheduled (W α ε : ℝ) : Prop where
  block (b) : Crop.Schedule (L.jobs b) W (C b) α ε
  combined : SweepQuote (L.quoteAll C) W L.mass α ε

lemma scheduled_of {W α ε : ℝ} (hc : ∀ b, 0 ≤ C b)
    (ha : α ∈ Set.Ioc 0 (1/4)) (ready : ∀ b j, Ready (L.jobs b j) W)
    (he : (L.quoteAll C).e ≤ Paid.budget α ε)
    (hw : 8 * (1 + (L.quoteAll C).c) ≤ W) : L.Scheduled C W α ε := by
  have step (b) : Paid (L.rate C b) (dueMass (L.jobs b)) :=
    Paid.combine (fun j => Paid.offer (ready b j) (hc b)) _
  have sumPaid : Paid (L.quoteAll C) _ := Paid.combine step _
  have hw₁ : 1 ≤ W := by linarith only [sumPaid.cap, hw]
  refine ⟨fun b => ⟨hw₁, hc b, ready b, (step b).sweepQuote ha ?_ ?_⟩,
    sumPaid.sweepQuote ha he hw⟩
  · exact (single_le_sum (fun b _ => (step b).err) (mem_univ b)).trans he
  · apply le_trans _ hw
    gcongr
    exact single_le_sum (fun b _ => (step b).cap) (mem_univ b)

end Lineup

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p} {x : Audition a f}

lemma Manifest.mass_eq (m : Manifest x) (i) :
    (m.crew i).mass = x.capsule.mass i := by
  rw [x.mass]
  exact prod_congr rfl (fun b _ => m.mass i b)

lemma Manifest.scheduled [PrepAPI] (m : Manifest x) {α ε : ℝ}
    (ha : α ∈ Set.Ioc 0 (1/4)) (he : 0 < ε) (C : w.B → ℝ) (hc : ∀ b, 0 ≤ C b) :
    ∃ W, ∀ᶠ i in a.U.f, (m.crew i).Scheduled C W α ε := by
  choose B hB using fun b => (m.fast b).aperture
  let W := max 1 (8 * (1 + ∑ b, C b * B b))
  have hw : 1 ≤ W := le_max_left ..
  have tend : Tendsto (fun i => ((m.crew i).quoteAll C).e) a.U.f (𝓝 0) := by
    simpa only [sum_const_zero] using! tendsto_finsetSum univ (fun b _ => (m.fast b).small)
  have pos : 0 < Paid.budget α ε := by have := ha.1; unfold Paid.budget; positivity
  use W
  filter_upwards [eventually_all.mpr hB, eventually_all.mpr fun b => ready (m.fast b) hw,
    tend.eventually (ge_mem_nhds pos)] with i hb hr he'
  apply Lineup.scheduled_of _ C hc ha hr he'
  refine le_trans ?_ (le_max_right ..)
  gcongr
  refine sum_le_sum fun b _ => le_trans ?_ (mul_le_mul_of_nonneg_left (hb b) (hc b))
  rw [mul_sum]
  exact le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
