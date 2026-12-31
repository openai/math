module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cameras.Cinema
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Effective

/-!
# Raw saturation test against positive-packet budgets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Anchor Almanac Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
variable [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

abbrev Scene (o : Outpost B) (S : FieldSetup F) (s : I → Shipment) (W : I → ℝ) :=
  Cameras (fun i => Sb (win (W i) (o.bundle S (s i).w)))

variable {W : I → ℝ}

structure Covers (P : Placard o b T s) (U : UFrame I) (μ m : ℝ)
    (c : Scene o S s W) (k : Plaque S → c.Target) : Prop where
  well : c.Well (widthTariff o T s U W) m
  gross (Ω) : c.Buys U (k Ω) (budget μ Ω * m)
  test (Ω d) : Banner.Plaint.Good d U Ω → c.Miss U (k Ω) (P.saleW W d) 0

structure Campaign (P : Placard o b T s) (U : UFrame I) (μ m : ℝ)
    (c : Scene o S s W) (k : Plaque S → c.Target) : Prop
    extends Covers P U μ m c k where
  split (Ω) (p : Finpartition Ω) : Charge U.f (k Ω) (p.parts.inf k) 0

variable {P : Placard o b T s} {U : UFrame I} {μ m : ℝ}
  {c : Scene o S s W} {k : Plaque S → c.Target}

lemma Covers.deploys (h : Covers P U μ m c k) (hm : 0 < m) : P.Deploys U μ W := by
  intro Ω s ε e
  have t := h.well.span _ (fun d => h.test Ω _ d.property) s
  exact ((h.well.gross hm t (h.gross Ω)).ev (lt_add_of_pos_right _ e)).mono fun _ a => a.le

variable [U.CI]

lemma invests (h : ∀ W, Tendsto W U.f atTop →
    ∃ (m : ℝ) (c : Scene o S s W) (k : Plaque S → c.Target),
      0 < m ∧ Covers P U μ m c k) :
    P.Invests U μ :=
  Placard.invests_iff.mpr fun W hw => by
    obtain ⟨_, _, _, pos, cover⟩ := h W hw
    exact cover.deploys pos

namespace Campaign

variable (h : Campaign P U μ m c k) (hw : Tendsto W U.f atTop)
  (r : P.Redeemed U μ)

include h hw r

lemma shot (Ω) {p} (px : P.Earns U Ω p) :
    Charge U.f (k Ω) (c.shoot (reduceRaw W p))
      (2 * (budget μ Ω - rk (P.giftW U W Ω)) * m) := by
  have pos := hw.eventually (eventually_gt_atTop 0)
  have d := r.invests.deploys pos
  refine h.well.bill (h.gross Ω) (fun z => h.test Ω _ z.property)
    (fun z => d.tracks z.property) ((d Ω).stores)
    (reduce_tracks pos px) (r.invests.giftW_le pos Ω) ?_
  rw [rk_reduce pos]
  exact r.invests.bound Ω

/-- At diverging widths, a campaign is approximated in charge by finite intersections of
shots from FG receipts, along *all* sufficiently fine partitions. -/
theorem charges
    {p : Plaque S → ∀ i, o.Cuts S (s i).w} (px : ∀ Ω, P.Earns U Ω (p Ω)) (Ω)
    (ε : ℝ) (e : 0 < ε) :
    ∀ᶠ s : Finpartition Ω in atBot,
      Charge U.f (k Ω) (s.parts.inf fun b => c.shoot (reduceRaw W (p b))) ε := by
  have m0 := h.well.nonneg
  let δ := ε / 2 / (m + 1)
  have pm : 0 < m + 1 := by linarith only [m0]
  have pd : 0 < δ := div_pos (by positivity) pm
  have de : 2 * δ * m ≤ ε := by
    have t : δ * (m + 1) = ε / 2 := div_mul_cancel₀ _ pm.ne'
    linarith only [t, pd]
  filter_upwards [(r.long _ hw).rich Ω δ pd] with s hs
  apply Charge.relax ((h.split Ω s).trans (Charge.infs (fun b _ => h.shot hw r _ (px b))))
  rw [zero_add, ← Finset.sum_mul, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs.le (by positivity)) m0).trans de

theorem agreement {k'} (h' : Campaign P U μ m c k') (Ω) : Charge U.f (k Ω) (k' Ω) 0 := by
  choose p px using P.exists_earns U
  refine Cost.of_ev fun ε e => ?_
  have d : 0 < ε / 3 := by positivity
  obtain ⟨s, a, b⟩ := ((h.charges hw r px Ω _ d).and (h'.charges hw r px Ω _ d)).exists
  exact Cost.ev (a.trans b.symm) (by linarith only [e])

end Campaign

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
