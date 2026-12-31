module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.FoldOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Drop
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Sale and softness
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}

namespace Vault

variable (Q : Vault D L)
variable {m n d : Machine L.P} {A B : Shape}
variable {E : Clear U R}

variable (p : Q.H.Pulse A) (f : A.pos ↪ m.A.pos)

theorem read_eq (E) (J) (k : ℝ) (i : I) :
    Q.H.read p m f E J k i =
      pay (Q.broadcast m E p f) (k - L.cost m (Q.H.column p) f) i
        (J.fees.refMap fun y => R.nGen.sub (y i)) := by
  rw [Radar.read, pay, broadcast, cut_tensor, cut_idle]
  have e : ((Q.radiate m p f).tensor (.idle D E)).c i + (k - L.cost m (Q.H.column p) f)
      = Q.H.cost p i + k := by
    simp only [Nozzle.tensor, Nozzle.idle, radiate, add_zero]
    ring
  rw [e]; rfl

private theorem live_tends (hm : L.Green m) (hl : Q.H.live p = true) (E) (t : ℝ) :
    Tendsto (tab (Q.broadcast m E p f) t) U.f
      (𝓝 (max t 0 * len _ (Q.hold m E))) := by
  let k := t + L.cost m (Q.H.column p) f
  obtain ⟨x,h⟩ := Q.sound.prices p k (max k 1) hl (le_max_left ..)
    (lt_of_lt_of_le one_pos (le_max_right ..))
  have e : L.L.fare (.leaf (x.plug f)) (L.L.cov m) = max t 0 := by
    have hm' : (L.L.cov m).IsHermitian := hm.pd.cov.hermitian
    rw [L.fare_leaf (x.plug f) h.individual hm', L.L.query_plug, h.column,
      ← M.var_submatrix]
    rw [show 1 + M.a * L.L.charge (x.plug f).stamp = t + _ from h.width,
      Arc.cost, add_sub_cancel_right]
  have lim := h.lim m f E [] (by simp [Folio.Fits])
  let B := x.cash
  let r := IsoA.tensor (.refl m.amb) (tBraid B E)
  change Tendsto _ _ (𝓝 (rk (r.hom.push (wing (L.S.link m (.leaf (x.plug f))) ⊤)))) at lim
  rw [rk_iso, wing, rk_iso, Sb.rk_tensor, Scene.rk_link, Sb.rk_top, L.jewel.fare _ hm, e] at lim
  rw [len_tObj, Q.len_ship, ← mul_assoc, mul_comm _ (L.S.total m)]
  refine lim.congr fun i => ?_
  rw [Q.read_eq, show k - L.cost m (Q.H.column p) f = t from add_sub_cancel_right ..]
  exact pay_nil ..

theorem off (hl : Q.H.live p = false) :
    Fold (Q.radiate m p f) (.idle D _) (.refl _) := by
  obtain ⟨hc,hd,hk⟩ := Q.sound.off p hl
  have e : L.cost m (Q.H.column p) f = 0 := by
    simp [Arc.cost, ModeAlg.rent, ModeAlg.var, hc, ModeAlg.sandwich_apply]
  apply Fold.congr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd] with i hi
    simp [Nozzle.idle, radiate, hi, e]
  · filter_upwards [hk m f] with i hi
    exact congrArg D.sub.incl.app hi

variable [OnClock D] [U.CI] [NozzleAPI]

theorem broadcast_soft (hm : L.Green m) (E) : Soft (Q.broadcast m E p f) := by
  cases hl : Q.H.live p with
  | false =>
    apply ((Q.off p f hl).symm.tensor (.refl _)).soft
    rw [idle_tensor]
    exact (hard_idle _).soft
  | true =>
    apply soft_of_tab
    · simpa [Tender.Small] using Q.live_tends p f hm hl E 0
    · simpa using Q.live_tends p f hm hl E 1

theorem radiate_soft (hm : L.Green m) : Soft (Q.radiate m p f) :=
  (Fold.runit _).soft (Q.broadcast_soft p f hm _)

theorem sale_of_prices {x} {k w} (h : Q.H.Prices L.L L.S p k w x) :
    Q.voice.Sale p k w x where
  individual := h.individual
  query := h.column
  width := h.width
  payout := h.payout
  quote {m E} f J hm hj ht := by
    choose g hg using fun s => (clearPlan U R).sub_surjective (Q.hold m E) ((Q.board m E).pull s)
    have lim := h.lim m f E (J.label g) (ht.label g)
    have back : Q.H.targets m E (J.label g) = J := by
      rw [Radar.targets, Folio.label, Folio.label, List.map_map]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro j jm
      change (_, (Q.board m E).push ((clearPlan U R).sub _ (g j.2))) = _
      rw [hg, Q.put_back (hj j jm)]
      rfl
    rw [back] at lim
    have hl := (Q.broadcast_soft p f hm E).tendsto_buy J.fees g
      (tendsto_const_nhds (x := k - L.cost m (Q.H.column p) f))
    rw [funext hg] at hl
    refine congrArg (· / L.S.total m) (tendsto_nhds_unique hl (lim.congr fun i => ?_))
    rw [Q.read_eq, Folio.fees_label, ← CutTilt.refMap_comp]
    rfl

end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
