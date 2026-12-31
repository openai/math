module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Budget
import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Warp
import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Weight

/-!
# Calibration of width and scheduling for a literal endpoint

Part of raw stock provenance (R), Paper 5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Filter Topology

variable {I : Type} {U : UFrame I}

abbrev draft (c : Card U) := c.tempo.design.seq

def Inventoried (U : UFrame I) (T : Roster I) (A : I → Tokens) : Prop :=
  ∀ᶠ i in U.f, A i ⊆ (T i).kit.tokens

/-- Stripe capacity and factor inventory for one speed. `threshold`, `width`:
agreement of labels using actual net widths of signed words (from
`Receipt`; grains divided by `fan`) and using nominal widths of
supply tokens. `budget`: absolute width constraint for inventories
incorporating even grain and companion widths. `tight`: sum of
squares. `spare`: stripe indices are little-o of stripe count
on any usage. Design and every word are frozen by the start of the
microscopic regime (zoom diverges on the inner filters). -/
structure TrueColor (S : Scheme) (c : Card U) (T : Roster I) : Prop where
  grow : Tendsto (fun i => (draft c i).n) U.f atTop
  issue : ∀ᶠ i in U.f, Receipt S (draft c i) (T i).kit.tokens ∧ Layout S (c.ticket i) (T i)
  small : Tendsto (fun i => ((draft c i).n : ℝ) ^ 2 * (delta S (draft c i) : ℝ)) U.f (𝓝 0)
  threshold : ∀ q, ∀ᶠ i in U.f, ∀ A ⊆ (T i).kit.tokens,
    q ≤ A.width S.col ↔ q ≤ net S (draft c i) A
  width : ∀ A, Inventoried U T A → ∀ x,
    (HasWidth U S.face A x ↔ S.face.supports x ∧
      Tendsto (fun i => net S (draft c i) (A i)) U.f (𝓝[≥] (x S.col)))
  budget : ∀ A, Inventoried U T A →
    (Touchdown.Budget U T.lane A ↔
      Tendsto (fun i => (load S (draft c i) (A i) : ℝ) / ((draft c i).n : ℝ) ^ 2) U.f (𝓝 0))
  tight : ∀ A, Inventoried U T A → Touchdown.Budget U T.lane A →
    Tendsto (fun i => (variance S (draft c i) (A i) : ℝ)) U.f (𝓝 0)
  spare : ∀ A, Inventoried U T A → BatchSpare U A →
    ∀ k, ∀ᶠ i in U.f, ∀ t ∈ A i, k * (row t + 1) ≤ stripes (draft c i).n
  design : c.tempo.regime.lo.Frozen (draft c)
  timing : ∀ A, Inventoried U T A → c.tempo.regime.lo.Frozen A
  regime : ∀ᶠ i in U.f, Tendsto (fun j => (c.ticket j).zoom) (c.tempo.regime.lo.inn i).f atTop

variable {S : Scheme} {c : Card U} {T : Roster I}

private lemma budget (roster : ∀ᶠ i in U.f, T i = {c.ticket i})
    (h : Smooth U S (draft c) T) {A : I → Tokens} (a : Inventoried U T A) :
    Touchdown.Budget U T.lane A ↔
      Tendsto (fun i => (load S (draft c i) (A i) : ℝ) / ((draft c i).n : ℝ) ^ 2) U.f (𝓝 0) := by
  have lane : ∀ᶠ i in U.f, T.lane i = (c.ticket i).lane :=
    roster.mono fun _ e => congrArg Ticket.lane (rear_ticket e)
  have g : Growing U T.lane :=
    h.growing.congr' (lane.mono fun _ e => congrArg Lane.n e.symm)
  unfold Inventoried at a
  have k : ∀ᶠ i in U.f, A i ⊆ (T.lane i).tokens := by
    filter_upwards [a, roster, lane] with i b e w
    rw [w, ← inventory e]
    exact b
  let f := fun i => (load S (draft c i) (A i) : ℝ)
  refine Iff.trans (Touchdown.budget_iff g k (f := f)
    ((h.fine.and a).mono (fun _ p => p.1.price p.2))) ?_
  refine tendsto_congr' ?_
  filter_upwards [lane] with i e
  rw [e]
  rfl

private lemma timing (roster : ∀ᶠ i in U.f, T i = {c.ticket i})
    (snow : c.tempo.regime.lo.Frozen (draft c))
    {A : I → Tokens} (a : Inventoried U T A) : c.tempo.regime.lo.Frozen A := by
  have ice : c.tempo.regime.lo.Frozen (fun i => (c.ticket i).lane.tokens) :=
    snow.comp fun d => Lane.tokens ⟨d.n, c.name, c.shape⟩
  unfold Inventoried at a
  refine ice.subset_finset ?_
  filter_upwards [roster, a] with i e k
  rw [← inventory e]
  exact k

/-- Widths and scheduling at a literal unary endpoint.
See also `earlier` in Warp for order across design sizes. -/
theorem calibrated (S : Scheme) (c : Card U) (T : Roster I)
    (shape : c.shape = S.face)
    (tone : S.tone c.name = .literal)
    (tempo : c.tempo.Valid)
    (roster : ∀ᶠ i in U.f, T i = {c.ticket i}) :
    TrueColor S c T := by
  have h : Smooth U S (draft c) T := smooth shape tone tempo roster
  have snow := tempo.design.frozen.mono tempo.separated
  refine
    { grow := h.growing
      issue := ?_
      small := h.delta_small
      threshold := h.threshold
      width := fun _ => h.width
      budget := fun _ => budget roster h
      tight := fun _ a b => h.variance_small a ((budget roster h a).mp b)
      spare := ?_
      design := snow
      timing := fun _ => timing roster snow
      regime := tempo.regime.fresh }
  · filter_upwards [h.fine, roster, h.growing.eventually (eventually_ge_atTop 8)] with i f e n
    exact ⟨f.receipt, layout e shape n f.legible⟩
  · intro A a
    unfold Inventoried at a
    refine sparse h.growing ?_
    filter_upwards [a, h.fine] with i k f t ht
    exact f.legible.n (k ht)

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
