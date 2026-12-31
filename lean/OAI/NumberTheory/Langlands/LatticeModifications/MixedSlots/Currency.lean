module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.GlobeAPI

/-!
# Settlement of prices

On sky, use the fee of the measured prices. For given divisor the fee is
equally the voice of one post sticker (base orientation). Striking that sticker
on the home lane therefore covers the fee on this lane.

Two more features:

* Given activation this also covers the fee on the actual trial lane:
  using all orientations licensed for this divisor.
* The home registry is rich: given activation and pole budget.
  Hence a bid buys the price; and in fact that bid forms the envelope on
  **actual** lane, not just home.

Thus we can analyze trial prices by pricing base bids.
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

namespace Slate

def fee (m : Slate a M) (d : VDivR M.param) : a.Sky → ℝ := voice (m.prices d)

namespace Licensed

variable {m : Slate a M} (h : m.Licensed)
include h

lemma fit d : Fit (s := w.base) (m.rules.post d) :=
  ⟨h.proper.steady h.pass, h.proper.regular d, h.proper.trap h.pass d⟩

lemma tendsto d (x : a.Sky) : Tendsto (m.prices d) x.f (𝓝 (m.fee d x)) :=
  Airworthy.tendsto (h.bounded d) x

lemma tends_at {s : w.Face} (d) {f : w.Label s}
    (e : ∀ᶠ i in a.U.f, ∀ y, m.prices d ⟨i, y⟩ = a.quote f ⟨i, y⟩)
    (x : a.Sky) :
    Tendsto (a.sticker s f.atD) x.f (𝓝 (m.fee d x)) :=
  (h.tendsto d x).congr' ((x.tendsto.eventually e).mono fun _ hy => hy _)

lemma post d (x : a.Sky) :
    Tendsto (a.sticker w.base (m.rules.post d).atD) x.f (𝓝 (m.fee d x)) :=
  h.tends_at d (h.sync d) x

lemma fee_flat t : m.fee (m.rules.flat t) = fun _ => t := by
  funext x
  have v := h.post (m.rules.flat t) x
  rw [h.proper.post_flat] at v
  exact tendsto_nhds_unique v tendsto_const_nhds

lemma fee_shave d t :
    m.fee (d + m.rules.flat (-t)) = (fun x => m.fee d x - t) := by
  funext x
  have v := h.post (d + m.rules.flat (-t)) x
  rw [← h.proper.shave_post] at v
  exact tendsto_nhds_unique v ((h.post d x).sub_const t)

lemma soft d : Soft (a.lane a.bank) (m.fee d) :=
  Airworthy.soft (h.bounded d) (a.lane_open _)

lemma spreads {A : Type*} [Preorder A] {P : Surface a.Sky A}
    (heat : Hot P) d z :
    (a.roll home w.base).Strikes P z (m.rules.post d).atD ↔
      P.Covers z (a.lane a.bank) (m.fee d) := by
  rw [a.strikes _ _ (h.post d)]
  refine ⟨fun ok x hx => ?_, fun yes => yes.subdomain (a.lane_home _)⟩
  obtain ⟨s, hs⟩ := a.lane_face _ hx
  obtain ⟨f, view⟩ := h.oriented d s
  have g := h.tends_at d view.sync
  exact (a.strikes _ _ g).mp (heat.expand
    ⟨view.steady, view.regular, view.trap⟩
    ((a.strikes _ _ g).mpr ok)) x hs

end Licensed
end Slate

variable {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]

/-- A powered scalar book. -/
structure Trading (τ : Antenna a) (B : OrderSheet a.U a.Pose A) : Prop where
  ramp : Nonempty (Ramp a)
  stock : Stock τ B
  hot : Hot B.surface

abbrev Trial.purse (a : Trial w) (B : OrderSheet a.U a.Pose A) :=
  B.surface.env (a.lane a.bank)

abbrev Slate.cost (m : Slate a M) (B : OrderSheet a.U a.Pose A) (d) :=
  (a.roll home w.base).bid B.surface (m.rules.post d).atD

namespace Slate.Licensed

variable [HaveLandings] [HaveLocale]

variable {τ : Antenna a} {B : OrderSheet a.U a.Pose A}
  {m : Slate a M} (h : m.Licensed) (r : Trading τ B)
include h r

lemma rich : B.surface.Rich ((a.roll home w.base).country a.U) := by
  -- Sampler for constant price pursuits.
  obtain ⟨L⟩ := r.ramp
  obtain ⟨T, sale, good⟩ := h.proper.all m.L h.weak 1 one_pos
  refine (r.stock.bank L T).rich_of_toll (sale.sells_of_tame w.globe.tame) fun k _ => ?_
  have le : (1:ℝ) • m.L - (m.L - M.cl (m.rules.flat k)) ∈ M.special.gd.weak := by
    rw [m.rules.flat_cl, sub_zero, one_smul, sub_self]
    exact M.special.gd.weak.zero_mem
  have g := r.hot.toll L ⟨h.fit (m.rules.flat k), h.fit 0, one_pos, sale.ball,
    good _ _ h.pass _ _ 1 one_pos le⟩
  rw [h.proper.post_flat, h.proper.post_zero] at g
  exact ⟨1, zero_le_one, g⟩

lemma cost_forms d :
    B.surface.Forms (m.cost B d) (a.lane a.bank) (m.fee d) := by
  intro u hu z
  rw [Registry.lower_bid_le (h.rich r) (h.proper.cap d) hu,
      ← h.fee_shave, ← h.spreads r.hot, ← h.proper.shave_post]
  rfl

lemma forms d :
    B.surface.Forms (a.purse B (m.fee d)) (a.lane a.bank) (m.fee d) :=
  Surface.forms_env ⟨_, h.cost_forms r d⟩

end Slate.Licensed
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
