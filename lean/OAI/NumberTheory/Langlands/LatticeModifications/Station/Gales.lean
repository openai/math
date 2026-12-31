module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CapsuleScan
public import OAI.NumberTheory.Langlands.LatticeModifications.Remark
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Vote
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusPrune

/-!
# Gale API on a station

This file gives the form of the sweep estimate. The physical window
and pole budget are chosen at the epoch; all requests are finite
(as to complexity parameters), but at the epoch we get one common
potential responding to the whole geometry within the budget. This lets
us test on long chains without extra error at each meromorphic test.

`Gales` is for the standard station capsule. `Climate` permits variations,
e.g., the extra drum notes for packing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station
open Filter Gale
open scoped Ac

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} (r : Station I l y)

/-- Nominal low-panel coefficients, already at limit clocks. -/
def votes (A : Badges) (b : Reserve) : Arrays S A.slots :=
  fun k s i => ∑ g ∈ A,
    if g.slot = k.val ∧ r.s0.side g.col = s then
      (r.x g).width * (b g).width * S.clock.vote (r.s0.color g.col) i
    else 0

lemma allows_reindex_gale {J : Type*} (f : J → I)
    (A : Badges) (N : ℕ) (i : J) (P : r.poses A (f i)) :
    (r.reindex f).Allows A N i P ↔ r.Allows A N (f i) P :=
  ⟨fun h => ⟨h.tier, h.inside⟩, fun h => ⟨h.tier, h.inside⟩⟩

lemma allowsMark_reindex {J : Type*} (f : J → I) (A : Badges) :
    (r.reindex f).AllowsMark A = fun N i => r.AllowsMark A N (f i) := by
  funext N i P
  exact propext (exists_congr fun _ => r.allows_reindex_gale ..)

variable [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

def Climate (U : UFrame I) (A : Badges) (c : Capsule C (r.poses A))
    (allowed : ℕ → ∀ i, Set (r.poses A i)) (w : Arrays S A.slots) : Prop :=
  ∀ N ε, 0 < ε → ∀ B : ℝ, ∀ α ∈ Set.Ioc (0:ℝ) (1/4),
    ∀ᶠ i in U.f, ∀ H, 0 < H → ∀ P ∈ Set.Icc 0 (B * H), ∀ W, H ≤ W → ∀ T,
      Nonempty (Forecast (r.v i) A.slots (c.scan i W H α T) (allowed N i) w H P ε N)

abbrev Gales (U : UFrame I) (A : Badges) (b : Reserve) (c : Capsule C (r.poses A)) :=
  r.Climate U A c (r.AllowsMark A) (r.votes A b)

variable {r} {U : UFrame I} {A : Badges} {b : Reserve}
  {c : Capsule C (r.poses A)}
  {allowed : ℕ → ∀ i, Set (r.poses A i)} {w : Arrays S A.slots}

lemma Climate.reindex (h : r.Climate U A c allowed w) {J : Type*} {V : UFrame J}
    {f : J → I} (hf : Tendsto f V.f U.f) :
    (r.reindex f).Climate V A (c.reindex f) (fun N j => allowed N (f j)) w := by
  intro N ε he B α ha
  exact hf.eventually (h N ε he B α ha)

lemma Gales.reindex (h : r.Gales U A b c) {J : Type*} {V : UFrame J}
    {f : J → I} (hf : Tendsto f V.f U.f) :
    (r.reindex f).Gales V A b (c.reindex f) := by
  erw [Gales, allowsMark_reindex]
  exact Climate.reindex h hf

end OAI.NumberTheory.Langlands.LatticeModifications.Station
