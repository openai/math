module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Fief
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.Settlement

/-!
# Fixed-width loads and their epoch bill

A load is a family of plain words of width approaching x from above,
on the palette g. Less than a tier: no leading marker.

It has an articulated glyph. Physical assays decompose on epochs. On
an epoch, the physical badges are fixed and on palette; positive width
and yaw regimes persist; the glyph varies only in the microscopic zoom.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH
open Supply PIT Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {d : Deck U} {g : Face}
  {A : I → Tokens} {x : Qty}

structure Load (d : Deck U) (g : Face) (x : Qty) (A : I → Tokens) : Prop where
  allowed : Allowed U d.kit g A
  plain : ∀ᶠ i in U.f, (A i).Plain
  width : HasWidth U g A x

theorem Tier.load {m b} (t : Tier d g b x A m) : Load d g x A :=
  ⟨t.allowed,t.plain,t.width.to_approach rfl⟩


abbrev enlarger (d : Deck U) (i : I) := (d.tray i).badgeZoom

/-- Epoch disclosure of badges. Inner years zoom, not the outer year. -/
structure Receipt (d : Deck U) (g : Face) (x : Qty) (A : I → Tokens) (i : I) : Prop where
  cash : glyph d A i = (A i).pay.withZoom (enlarger d i)
  fixed : ∀ᶠ j in (d.epoch.inn i).f, A j = A i
  paid : ∀ᶠ j in (d.epoch.inn i).f,
    glyph d A j = (A i).pay.withZoom (enlarger d j)
  wide : x ≤ (A i).pay.width
  mild : ∀ b ∈ (A i).pay, b.exp < 1
  on : Terrain.On (d.epoch.inn i) g (A i).pay (enlarger d)

namespace Receipt
variable {i : I} (h : Receipt d g x A i)

include h

theorem supported : g.supports (A i).pay.width := by
  intro c nc
  exact Finset.sum_eq_zero fun _ hb => ite_eq_right (by rintro rfl; exact nc (h.on.col hb))

theorem white (w : g.White x) : g.White (A i).pay.width where
  supports := h.supported
  nonneg := w.nonneg.trans h.wide
  positive r hr := let ⟨_,e⟩ := w.positive r hr; ⟨_, e.trans_le (h.wide _)⟩

theorem live {a b} (ha : 0 ≤ a) (l : XP.Live g a x b) :
    XP.Live g a (A i).pay.width b :=
  ⟨h.white l.white, l.nonneg, l.le.trans <| mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => h.wide _) ha⟩

end Receipt

namespace Load
variable (h : Load d g x A)
include h

theorem receipts (v : d.Valid) : ∀ᶠ i in U.f, Receipt d g x A i := by
  have cash : ∀ᶠ i in U.f, glyph d A i = (A i).pay.withZoom (enlarger d i) := by
    filter_upwards [h.plain] with i p
    rw [← p.base (d.tray i)]
    rfl
  filter_upwards [cash, v.freeze h.allowed.valid, d.epoch.eventually_iff.mp cash, h.width.le,
    h.plain,h.width.current,h.allowed.valid,h.allowed.fits,v.race]
    with i cash fix paid wide pl curr aa fit race
  have badges := pl.badges (v.tray_names i) aa
  refine ⟨cash, fix, ?_, wide.trans pl.lower, ?_, ⟨pl.face fit curr, race.flight.mono badges⟩⟩
  · filter_upwards [paid,fix] with j p e
    rw [p, e]
  · intro b hb
    obtain ⟨r, rfl⟩ := (Tray.of_badge (badges hb)).2
    exact r.expo.2.2

theorem pay_width (v : d.Valid) :
    Approaches U g (fun i => (A i).pay.width) x where
  supports := h.width.supports
  current := (h.receipts v).mono fun _ a => a.supported
  le := (h.receipts v).mono fun _ a => a.wide
  tendsto := tendsto_pi_nhds.mpr fun c => Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr <|
    v.pay (h.allowed.valid.and h.plain) c
      (Rat.isEmbedding_coe_real.tendsto_nhds_iff.mp (tendsto_pi_nhds.mp h.width.tendsto c))

end Load
end OAI.NumberTheory.Langlands.LatticeModifications.KH
