module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Ramp
public import OAI.NumberTheory.ShaFiniteness.Slots
public import OAI.NumberTheory.ShaFiniteness.Tensor.Fee
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Param MeasureTheory

namespace Budget

variable (u : Param)

structure Plan (D : Script) (q : ℚ) where
  g : Gauge D
  ok : g.OK
  lo : (D.n : ℝˢ) * std (scale q * u.L ^ 2) ≤ g.J
  hi : (g.J : ℝˢ) ≤ (D.n : ℝˢ) * std (2 * (scale q * u.L ^ 2))
  N : ℕ
  [pos : NeZero N]
  many : 64 ∣ N
  dvd : std N ∣ g.J
  fine : u.P ^ (100 * A) ≤ (N : ℝ) * Gauge.Ramp.slack D

attribute [instance] Plan.pos

def mark (N : ℕ) (x : ℝ) : Fin (N+1) :=
  ⟨min N ⌈N * u.L * x⌉₊, Nat.lt_succ_of_le (min_le_left ..)⟩

def request (N : ℕ) (x : ℝ) (i : Fin N) : Fin (N+1) :=
  mark u N (x - tilt N i)

variable {u} {D : Script}

def thinner (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1)) : Option Stamp :=
  if h : 0 < i.val then
    some (thinSlot q (i.val / (N : ℚ)) (by have := NeZero.pos N; positivity))
  else none

lemma thinner_spec (q : ℚ) (N : ℕ) [NeZero N] (i : Fin (N+1))
    (s : Stamp) (hs : thinner q N i = some s) :
    s ∈ targetMenu ∧ s.Thin (actSlot q) := by
  unfold thinner at hs
  split at hs
  · cases hs
    refine ⟨thinSlot_mem .., thinSlot_thin _ _ ?_⟩
    have := NeZero.pos N
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  · cases hs

abbrev band : Set ℝ := Set.Ioc (-(4*C0)) (2*C0)

namespace Plan
variable {q : ℚ} (p : Plan u D q)

def ofRequests (r : Fin p.N → Fin (p.N+1)) : p.g.Ramp where
  slot := actSlot q
  N := p.N
  thinner i := thinner q p.N (r i)
  thin _ _ he := (thinner_spec _ _ _ _ he).2

def ramp (x : ℝ) : p.g.Ramp :=
  p.ofRequests (request u p.N x)

def fee (x : ℝ) : Fee D := (p.ramp x).fee p.ok

lemma valid (x : ℝ) : (p.fee x).Valid targetMenu where
  mem := actSlot_mem _
  thinner hp := by
    cases hp
    exact fun _ _ he ↦ thinner_spec _ _ _ _ he

def ticket (f : Fee D → ℝ) : ℝ :=
  ∫ x in band, f (p.fee x)

def bill (f : Fee D → ℝ) : ℝ :=
  (f (.ordinary (actSlot q)) + p.ticket f) / (scale q * u.L ^ 3)

lemma bill_congr {f f' : Fee D → ℝ} (h : ∀ b, b.Valid targetMenu → f b = f' b) :
    p.bill f = p.bill f' := by
  unfold bill ticket
  rw [h _ (Fee.valid_ordinary (actSlot_mem _))]
  simp_rw [h _ (p.valid _)]

end Plan

lemma monotone_mark (u : Param) (N : ℕ) : Monotone (mark u N) := by
  intro x y h
  exact min_le_min le_rfl (Nat.ceil_mono
    (mul_le_mul_of_nonneg_left h (by have := u.L_pos; positivity)))

lemma measurable_request (u : Param) (N : ℕ) :
    Measurable (request u N) := by
  apply Measurable.of_eval
  intro i
  exact (monotone_mark u N).measurable.comp (measurable_id'.sub_const _)


lemma integrable_request (u : Param) (N : ℕ) (f : (Fin N → Fin (N+1)) → ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] : Integrable (fun x ↦ f (request u N x)) μ := by
  have h : Integrable f (μ.map (request u N)) := .of_finite
  exact (integrable_map_measure h.1 (measurable_request ..).aemeasurable).mp h

namespace Plan
variable {q : ℚ} (p : Plan u D q)

lemma integrable (f : Fee D → ℝ) : IntegrableOn (fun x ↦ f (p.fee x)) band volume :=
  integrable_request _ _ (fun r ↦ f ((p.ofRequests r).fee p.ok))

lemma ticket_isFee : IsFee p.ticket := by
  let μ := (volume.restrict band).map (request u p.N)
  have e : p.ticket = fun f ↦ ∑ r, μ.real {r} * f ((p.ofRequests r).fee p.ok) := by
    ext f
    have h : Integrable (fun r ↦ f ((p.ofRequests r).fee p.ok)) μ := .of_finite
    exact (integral_map (measurable_request ..).aemeasurable h.1).symm.trans (integral_fintype h)
  rw [e]
  exact IsFee.sum (fun _ _ ↦ (IsFee.proj _).const_mul measureReal_nonneg)

lemma bill_isFee : IsFee p.bill :=
  ((IsFee.proj _).add p.ticket_isFee).div_const (by money)
lemma pieces_le {f : Fee D → ℝ} (hf : 0 ≤ f) (h : p.bill f ≤ 21) :
    f (.ordinary (actSlot q)) ≤ scale q * u.L ^ 4 ∧ p.ticket f ≤ scale q * u.L ^ 4 := by
  have h₁ : 0 ≤ f (.ordinary (actSlot q)) := hf _
  have h₂ : 0 ≤ p.ticket f := p.ticket_isFee.nonneg hf
  rw [bill, div_le_iff₀ (by money)] at h
  have h' : 21 * (scale q * u.L ^ 3) ≤ scale q * u.L ^ 4 := by money
  constructor <;> linarith

end Plan
end Budget
end OAI.NumberTheory.ShaFiniteness
