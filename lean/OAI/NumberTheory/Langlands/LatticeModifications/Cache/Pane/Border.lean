module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-! Width geometry at a trolley. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Stereo


theorem spread_mono {F} {b : Tide.Bay F} {x y : Qty} (h : spread b x)
    (e : x ≤ y) (s : F.supports y) : spread b y := by
  refine ⟨⟨⟨s, h.1.1.nonneg.trans e, ?_⟩, h.1.2.trans_le (Rat.cast_le.mpr (e _))⟩,
    fun c a => (h.2 c a).trans_le (e _)⟩
  intro r hr
  exact (h.1.1.positive r hr).imp fun _ p => p.trans_le (e _)

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U t.fx t.fy m} {M : Type} {σ : Tide.Strait t} {c : Trolley h M} {p : x.Buttons} {s : ℕ → ℕ}
    (k : Market p s σ c) {v w : h.seed} {u z : h.tX.Packet}

private theorem support : t.fx.supports (v.grain.width + u.val.tag.width) :=
  have gv : h.hedgeX.Grown v.grain := v.2
  gv.width.supports.add u.ok.approaches.supports

theorem seed_le (e : h.Edge v w) : v.grain.width ≤ w.grain.width :=
  have gv : h.hedgeX.Grown v.grain := v.2
  have gw : h.hedgeX.Grown w.grain := w.2
  le_of_tendsto_of_tendsto gv.width.tendsto gw.width.tendsto e.legal.width

include k

theorem Market.hot_add (a : v.grain.width ≤ w.grain.width)
    (b : u.val.tag.width ≤ z.val.tag.width) : c.HotX v u → c.HotX w z := by
  unfold Trolley.HotX
  rw [k.lx]
  exact fun h => spread_mono h (add_le_add a b) support

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

