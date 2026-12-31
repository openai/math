module

public import OAI.NumberTheory.Langlands.LatticeModifications.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Audible

/-!
# Even through seasons: occupied tiers

We add assurance that not only are we doing honest measurements at
these locations, but also some tier is occupied. Even for a conclusion
about the entire inventory era (as long as the terrain is still in season
for such a conclusion).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open LatticeModifications Supply
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {y : ℕ → S.QuakeShape}

section
variable {p : Nat.Primes} {l : S.Scope p}

/-- All slots have sites in this tier. -/
def Occupied (t : Terrain l y) (f : Face) (n : ℕ) : Prop :=
  ∀ z ∈ f.slots, ∃ x : (t.venue.quake z).Pair, x.Tier n

theorem Occupied.audible {t : Terrain l y} {f : Face} {n} (h : Occupied t f n)
    {w : Sigils} (hw : w.forget.slots ⊆ f.slots) :
    ∃ P : t.poses w.forget, t.Allows w n P := by
  choose x hx using fun z : w.forget.slots => h z (hw z.property)
  refine ⟨⟨x, fun _ => S.chart.atPt 0⟩, hx, ?_⟩
  intro i hi
  refine ⟨0, ?_, rfl⟩
  rw [Set.mem_ofPred_eq, norm_zero]
  exact (half_pos (Chip.side_pos ..)).le

end

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]
variable {I : Type} {o : Outpost B} {l : S.Scope o.p}
variable {U : UFrame I} {f : Face} {T : I → Terrain l y}

private lemma at_slot (income : o.Income l)
    (h : Terrain.Season U f T) {z} (hz : z ∈ f.slots)
    (k : I → ℕ) (hk : Tendsto k U.f atTop) :
    ∃ n, ∀ᶠ i in U.f, ∃ x : ((T i).venue.quake z).Pair, x.Tier n := by
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  let b := { (default : Badge) with col := c }
  have on : Terrain.On U f {b} (fun i _ => k i) := by
    refine ⟨?_, ⟨fun _ _ => bigMicro_zoomMicro hk, ?_, Royal.singleton _⟩⟩
    · rw [Badges.face, Finset.image_singleton]
      exact Finset.singleton_subset_iff.mpr hc
    · intro a ha b' hb _ ne
      exact (ne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  obtain ⟨_, fit, climate⟩ := h.limit
  have paid := (income climate fit on (Finset.singleton_nonempty b)).paid
    (by rw [Badges.slots, Finset.image_singleton, Finset.card_singleton])
  obtain ⟨n, hab⟩ := OZero.audible (climate.valid on) paid
  refine ⟨n, ?_⟩
  filter_upwards [hab] with i ⟨P, hp⟩
  have hb : b.slot ∈ ({b} : Badges).slots := by
    rw [Badges.slots, Finset.image_singleton]
    exact Finset.mem_singleton_self _
  exact ⟨_, hp.tier ⟨_, hb⟩⟩

/-- Uniform tier through any season. -/
theorem occupied (income : o.Income l) (h : Terrain.Season U f T) :
    ∃ n, ∀ᶠ i in U.f, Occupied (T i) f n := by
  have each (z : f.slots) :
      ∃ n, ∀ᶠ i in U.f, ∃ x : ((T i).venue.quake z).Pair, x.Tier n := by
    let V := U.bind fun _ => UFrame.omega
    let π : V.Reindex U := UFrame.bindFst ..
    have climbs : Tendsto Sigma.snd V.f atTop := by
      refine tendsto_atTop.2 fun b => (UFrame.eventually_bind _).mpr (.of_forall fun i => ?_)
      exact (eventually_ge_atTop b).filter_mono UFrame.omega_le_atTop
    obtain ⟨n, hn⟩ := at_slot income (h.reindex π) z.property _ climbs
    exact ⟨n, π.eventually_iff.mp hn⟩
  choose n hn using each
  refine ⟨Finset.univ.sup n, ?_⟩
  filter_upwards [eventually_all.mpr hn] with i hi
  intro z hz
  obtain ⟨x, hx⟩ := hi ⟨z, hz⟩
  exact ⟨x, hx.mono (Finset.le_sup (Finset.mem_univ _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
