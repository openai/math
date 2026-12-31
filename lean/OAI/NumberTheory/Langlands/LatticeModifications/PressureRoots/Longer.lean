module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab.Recovery

import OAI.NumberTheory.Langlands.LatticeModifications.Width

/-!
# Larger windows and fixed budgets

`force:growing` asks one finite budget array that works for larger widths,
with the duration sufficient. The budget may be fixed before the speed
limit. A uniform witness across horizons:
the per-array recession rate on positive heights doesn't care about
viewport. For transfer on any one horizon use a viewport tuned
to that horizon. Extend from ultrafilters by Recovery.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter _root_.MeasureTheory
open scoped _root_.Topology

variable {I : Type}

namespace Bank

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  (b : Bank) (r : Station I l y) (a : Badges) (U : UFrame I)
  {K : LabelKit} {R : RateAtlas K}

abbrev program [GenericKit.{0}] (f : Fleet R p) (v : Viewport U) : Program f U l y where
  r := r
  A := a
  P := ⊤
  v := v
  tier := b.tier r a
  tier_mono := b.tier_mono r a

end Bank

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {U : UFrame I}
  {f : Fleet R p} {j : Program f U l y}
  {Ω : Type*} [MeasurableSpace Ω]

private lemma cost_rate (j : Program f U l y) (v : ∀ i, j.v.width i = 1)
    (a : j.Sample) (i) (e) (h) (hp : 0 < h) (hw : h ≤ j.v.W i) :
    j.length (fun _ => h) a i e = h * j.rate a i h e := by
  simp only [Program.length, Program.rate, Capsule.cost, Capsule.item, Capsule.rate, v,
    one_mul, rk_sup_genTail_eq _ _ hw]
  rw [mul_comm h _, mul_comm h _, ← div_div, div_mul_cancel₀ _ hp.ne']

/-- Transfer a lower bound attained by a fixed recession array.
`c` is the fixed positive starting height. -/
lemma Relay.hit {A : Assay j.poses Ω} {s : Ω → f.Single} (g : Relay j A s)
    {c d} (hc : 0 < c) {a : j.Sample} (ha : a ∈ j.arrays)
    (h : ∀ᶠ i in U.f, ∀ h, c ≤ h → ∀ e, d ≤ j.rate a i h e) {b} (lo : b < d) :
    A.Hits U.f a c b := by
  refine ⟨g.arrays.symm ▸ ha, ?_⟩
  filter_upwards [h, g.near ⟨a,ha⟩ (d-b) (by linarith)] with i hh near
  rintro h ⟨hp,hw⟩
  rw [g.W] at hw
  obtain ⟨hint,he⟩ := near (fun _ => h) h (hc.trans_le hp) hw (fun _ _ => le_rfl)
  have bound e : h * b ≤ A.total (fun _ => h) a i e := by
    have t := (abs_le.mp (he e)).1
    rw [cost_rate _ g.width _ _ _ _ (hc.trans_le hp) hw] at t
    have z := mul_le_mul_of_nonneg_left (hh h hp (s e)) (hc.trans_le hp).le
    linarith
  let := g.probability
  refine ⟨hint, fun r => ?_⟩
  cases r
  · exact bound _
  · simpa [Assay.read] using integral_mono (integrable_const _) hint bound

theorem Relay.sampled (L : Lab S p) (j : Program f U l y)
    (width : ∀ i, j.v.width i = 1) {d} (grows : j.Grows d)
    (relay : ∀ s, L.Allowed j.r j.A U.f s →
      ∃ v σ, Relay ({ j with v := v } : Program f U l y) (L.sample j.r j.A j.tier s) σ) :
    L.Sampled j.r j.A j.tier U.f d := by
  intro c hc ε hε
  obtain ⟨a,ha,H⟩ := grows c hc _ (half_pos hε)
  refine ⟨a,fun s hs => ?_⟩
  obtain ⟨v,σ,g⟩ := relay s hs
  refine g.hit (d := d-ε/2) hc ha ?_ (by linarith)
  filter_upwards [H] with i h t ht e
  have le : j.v.width i * c ≤ t := by rwa [width, one_mul]
  exact (h t le).2 (.pin e)

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
