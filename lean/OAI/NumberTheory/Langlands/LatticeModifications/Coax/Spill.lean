module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Gusset
import OAI.NumberTheory.Langlands.LatticeModifications.Coax.Brief
import OAI.NumberTheory.Langlands.LatticeModifications.Calendar.Kindle

/-!
# Wheel issuance with Sleeve budget

Like `Age.drum_ready` and `Coax.drum_budget`. Use a lit leading lane;
then the same bounds on usage give even the Sleeve budget.

Intended for use with `Coax`: calibrated rulers simultaneously in
the native presentation (untrimmed policy) and eligible for
reprinting in the Full Strict tester at Sleeve policy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax

open Emission Supply PIT Filter FolioSleeve

variable {I σ : Type} {U : UFrame I} [Finite σ]

private theorem wick_wheel {M : Machine I} {p : σ → Forge M} (z : Forge.Wheel p)
    (h : ∀ a, ∀ᶠ i in U.f, Wick.pool ((z a).grid.whole i)) :
    ∀ᶠ i in U.f, Wick.pool (z.atlas.whole i) := by
  let := Fintype.ofFinite σ
  filter_upwards [eventually_all.mpr h] with i hi
  dsimp only [Atlas.whole, Forge.Wheel.atlas]
  rw [Batch.use_unit, Finset.empty_union]
  intro t ht
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp ht
  exact hi a _ ha

variable {T : Theme I} {K : Ac.{0}} [Tensor K] {x : Years K T}

open Touchdown

theorem sleeveWheel {p : x.Buttons} {s d F m}
    (h : x.Age U p s d F m)
    {lit : ℕ → Bool} {t : Tempo U}
    (same : ∀ c ∈ d, c.tempo = t)
    (existsLit : ∃ c ∈ d, lit c.name = true)
    {D : Daylot σ} (v : D.Ok F s) :
    ∃ z : x.Floatwheel p m D, z.Ready U F ∧ tailor t lit z.atlas.whole := by
  obtain ⟨c, hc, ok⟩ := existsLit
  have lane := FolioSleeve.leading h.decks hc
    (by rw [same c hc, same _ (h.decks.valid.last_mem h.decks.nonempty)])
  let L i := LoomPlan.hireFrom (c.lane i) (x i).rolesTest
  have sound : LoomPlan.Sound L (m.station U F) (fun i => (x i).rolesTest) :=
    LoomPlan.hireFrom_sound lane.1
      (lane.2.mono fun _ k => k.has) h.basic.roles .zero
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat (α := σ)
  let B := x.spokes p m D
  let z : x.Floatwheel p m D :=
    fun a => (B a).pack L (e a) F (.any _) ((B a).maxRef L)
  refine ⟨z, Years.Floatwheel.Ready.of_ready h v ?_ ?_, tailor.sleeve (same c hc) ok ?_ ?_⟩
  · intro a
    exact Forge.ready_pack (p := B a) sound (v.sun a).supports (v.sun a).nonneg
      (Forge.grows_max sound _) (.of_forall fun _ => le_rfl)
      (h.stocks.axis_stock s h.sound F (D.ray a) _ _)
  · exact fun _ _ ne => sound.inj.mono fun i f =>
      (L i).disjoint_foot f (inj.ne ne) _ _ _ _
  · exact wheel_budget z fun a =>
      pack_budget sound (lithe_card c) (B a) (v.sun a).supports (v.sun a).nonneg
        (.of_forall fun _ => le_rfl) _ _
  · refine wick_wheel z fun a => (pack_support sound (B a) (v.sun a).supports (v.sun a).nonneg
      (.of_forall fun _ => le_rfl) (e a) (.any _)).mono fun _ k t ht => ?_
    rcases Finset.mem_union.mp (k ht) with hin | hin <;> exact Calendar.wick_mini _ hin

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
