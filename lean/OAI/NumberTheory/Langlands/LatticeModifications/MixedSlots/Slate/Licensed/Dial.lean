module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Residents
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lights
public import OAI.NumberTheory.Langlands.LatticeModifications.Capture

/-!
# Hearing the settlement on countably many poles

The economic clearance results must support measurement in mean. For this,
provide countable witnesses, using the sampler's lights (exception budgets).
True bills from these detectors, at sufficient depth: they live in the actual
lane, and post sticker is controlled right at bill poles as well as at bill centers.

This is where activation with a lag law for actual physical boxes and
pole radio uniformity come together.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Campaign Trial AG _root_.Topology
open Sampling
attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {a : Trial w} {O : Layer (w.shape w.base)} {M : Farm O}

namespace Slate.Licensed

open Scene

variable {m : Slate a M} (h : m.Licensed)
include h

lemma resident (L : Ramp a) (d : VDivR M.param) :
    ∀ᶠ R : ℝ in atTop, ∀ c : w.Claim w.base,
      (ordinary l w.Slot).Honest c.toPacket →
      (ordinary l w.Slot).Prime c.toPacket →
      ∀ t, (∀ z ∈ c.sel, (m.rules.post d).atD z c.x = t) →
        ∀ x ∈ a.U.sees (L.zone c R), x ∈ a.lane a.bank ∧ m.fee d x = t := by
  obtain ⟨q, g⟩ := h.proper.regular d
  filter_upwards [eventually_ge_atTop q, eventually_gt_atTop 0, a.depart w.base]
    with R ge pos depart c hon prime t price x hx
  obtain ⟨n, take, bounded, label⟩ := ((depart c.x).and
    ((a.bounded_cross w.base c.x pos).and (Watcher.Sailing.labels hon))).exists
  have ok : ∀ᶠ y in x.f, y ∈ a.tierAt home n ∧
      a.sticker w.base (m.rules.post d).atD y = t := by
    change ∀ᶠ y in x.f, y ∈ L.zone c R at hx
    filter_upwards [hx, x.tendsto.eventually take,
      x.tendsto.eventually (L.of_zone c R pos), x.tendsto.eventually (a.close w.base R)]
      with y hy hk hz close
    obtain ⟨near, trace⟩ := hz y.2 hy
    obtain ⟨z, hs, eq⟩ := prime _ trace
    change z = _ at eq
    subst z
    constructor
    · refine hk y.2 near fun b => ⟨fun j => ⟨label _ hs ⟨b,j⟩, fun s => ?_⟩,
        ((L.zone_mem c).mp hy b).1⟩
      exact (((y.2 b).pair j).bounded_both (w.base b j) s n).mp (bounded _ _ near ⟨b,j⟩)
    · exact (g.plateau R ge _ _ _ (near.trans (close _).symm).near).trans (price _ hs)
  exact ⟨a.lane_home _ (Set.mem_iUnion.mpr ⟨n, ok.mono fun _ => And.left⟩),
    tendsto_nhds_unique ((h.post d x).congr' (ok.mono fun _ => And.right)) tendsto_const_nhds⟩

variable [HaveLandings] [HaveLocale]

private structure Ticket (m : Slate a M) (L : Ramp a) (d) (c : w.Claim w.base)
    (R t : ℝ) : Prop where
  pos : 0 < R
  price : ∀ z ∈ c.sel, (m.rules.post d).atD z c.x = t
  accurate : ∀ x ∈ a.U.sees (L.zone c R), x ∈ a.lane a.bank ∧ m.fee d x = t

private lemma lights (L : Ramp a) (d) {H : ℝ} (nn : 0 ≤ H) :
    ∃ T : w.Sampler w.base, Drill T (m.rules.post d) (m.rules.post 0) 1 ∧
      ∃ s : Set (w.Claim w.base × ℝ), s.Countable ∧
        (∀ j : s, ∃ t, Ticket m L d j.val.1 j.val.2 t) ∧
        Lights s (pier T) Poster.area (w.shape w.base).dim (w.factor w.base) H 1 := by
  obtain ⟨J, hw, hj⟩ := h.proper.cushion (m.L - M.cl d)
  obtain ⟨T, sale, flash⟩ := h.proper.all J hw 1 one_pos
  refine ⟨T, ⟨h.fit d, h.fit 0, one_pos, sale.ball,
    flash _ _ h.pass d 0 1 one_pos (by rwa [one_smul])⟩, ?_⟩
  obtain ⟨tests, ht, constant⟩ := sticker_tests _ (h.proper.lc d)
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.resident L d)
  obtain ⟨s, ct, good, ls⟩ := (w.globe.tame.looped (one_smul _)
    sale.openForSale.sellable ht).lights nn (w.factor w.base) 1 r
  refine ⟨s, ct, ?_, ls⟩
  rintro ⟨⟨c, R⟩, hin⟩
  obtain ⟨ge, pos, hon, pure, z, hz⟩ := good _ _ hin
  have price y hy := constant _ y z (fun _ h => pure.2 _ h y hy z hz)
  exact ⟨_, pos, price, hr R ge c hon pure.1 _ price⟩

lemma hears (τ : Antenna a) (L : Ramp a) (d) :
    ∃ Γ : Set (Set a.Point), Γ.Countable ∧
      ∀ {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
        {B : OrderSheet a.U a.Pose A},
        Trading τ B → Hears B Γ (a.lane a.bank) (m.fee d) := by
  obtain ⟨H, b⟩ := h.proper.cap d
  obtain ⟨T, drill, s, count, good, ls⟩ := h.lights L d (le_max_left 0 H)
  choose t tick using good
  have := count.to_subtype
  refine ⟨⋃ j : s, τ.tests L j.val.1 _ (tick j).pos (t j),
    Set.countable_iUnion (fun _ => τ.count ..),
    fun {_} _ _ _ _ {B} r => ?_⟩
  let radio (j : s) := r.stock.radio L j.val.1 _ (tick j).pos (t j)
  have sees (j : s) t' (ht : t' ∈ τ.tests L j.val.1 _ (tick j).pos (t j)) x (hx : x ∈ a.U.sees t') :=
    (tick j).accurate x (a.U.sees_mono (τ.sub _ _ _ _ _ _ ht) hx)
  constructor
  · intro t' ht
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    exact ⟨(radio j).writes _ hj, fun _ hx => (sees j t' hj _ hx).1⟩
  · intro z hz
    refine (h.spreads r.hot d z).mp (ls.strikes (r.stock.bank L T) (h.rich r)
      (fun _ _ => le_max_of_le_right (b ..)) le_rfl (r.hot.toll L drill) ?_ ?_)
    · rw [h.proper.post_zero]
      exact Registry.strikes_free le_rfl
    · intro c R hi y hy _
      let j : s := ⟨(c, R), hi⟩
      have e : (m.rules.post d).atD y c.x = t j := (tick j).price y hy
      rw [e]
      exact ((radio j).hears z fun t' ht => hz t' (Set.mem_iUnion.mpr ⟨j, ht⟩)
        (t j) (fun x hx => (sees j t' ht x hx).2.ge)).covers

end Slate.Licensed
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
