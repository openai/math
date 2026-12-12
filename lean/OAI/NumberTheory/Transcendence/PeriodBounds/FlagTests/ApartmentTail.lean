module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.MaskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Energy
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic

/-!
# Tail on a deck

The price upper bound relative to a finite hub gives the tail
from the origin; convexity in masks implies the general tail
(for differences of positions). This works before knowing the
points are in the component.

Adapts Conjecture.Template.Close.Tail in particular for the finite hub
calculation and passing to the limit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis GHZ
open Filter Topology

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

private def gapFee (b : VolumeData) (h : ℝ) (p : Tile X) :=
  p.gen.fee b h + p.pay

variable (b : VolumeData) (h : ℝ)

private lemma gapFee_pane (g : AddCommGroup X) (u v : ℝ) :
    gapFee b h (pane g u v) ≤
      ((dist (b.hub h) (wall u) + dist (b.hub h) (wall v)) / 2 - h) *
        Real.log (Fintype.card X) := by
  classical
  unfold gapFee pane
  split
  · exact (Tile.fee_curtain ‹_› b h).le
  rename_i k
  rw [add_comm (dist ..), ← Tile.fee_curtain (le_of_not_ge k)]
  refine add_le_add ?_ le_rfl
  let F := Table.any g
  have s : Surj F.wing :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, F.mul_conjTranspose⟩
  let p := Tile.curtain X v u
  calc
    _ ≤ (p.push F.wing s).gen.fee b h := by
      obtain ⟨E,l,r⟩ := (TileEquivalent.turn_curtain (f := .arch) (t := b.t)
        F Fintype.card_pos v u s).2.2
      simpa using! Gen.fee_le b h r.symm (Cost.tp l) (Cost.op l)
    _ = _ := Gen.fee_of_unitary _ _ _ F.mul_conjTranspose rfl b h

private lemma gapFee_prod (p : Tile X) (q : Tile Y) :
    gapFee b h (p.prod q) = gapFee b h p + gapFee b h q := by
  simp only [gapFee, Tile.prod, Gen.fee_prod]
  ring

omit [Nonempty X] [Nonempty Y] in
private lemma gapFee_rows (p : Tile X) (e : Y ≃ X) :
    gapFee b h (p.rows e) = gapFee b h p :=
  congrArg (· + p.pay) (Gen.fee_reindex ..)

variable {h}

private lemma pane_le (hh : 0 < h) (g : AddCommGroup X) (u v : ℝ) :
    gapFee b h (pane g u v) ≤
      (Real.log (Fintype.card X) / 2) * (u^2 + v^2) / (2*h) := by
  refine (gapFee_pane ..).trans ?_
  rw [VolumeData.hub, Side.dist_hub_wall, Side.dist_hub_wall]
  have he : (Real.sqrt (h^2 + u^2) + Real.sqrt (h^2 + v^2)) / 2 - h ≤
      (u^2/(2*h) + v^2/(2*h))/2 := by
    linarith [GHZ.sqrt_sub_le hh u, GHZ.sqrt_sub_le hh v]
  exact (mul_le_mul_of_nonneg_right he
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))).trans_eq (by ring)

private lemma fee_zero (hh : 0 < h) : gapFee b h (Tile.curtain X 0 0) = 0 := by
  rw [gapFee, Tile.fee_curtain le_rfl, VolumeData.hub, Side.dist_hub_wall]
  simp [Real.sqrt_sq hh.le]

private lemma panes_le (hh : 0 < h) {n} (g : AddCommGroup X) (p : Pos n) :
    gapFee b h (panes g p) ≤ energy (Real.log (Fintype.card X)) p / (2*h) := by
  induction n with
  | zero =>
    rw [panes, fee_zero b hh]; simp [energy]
  | succ n ih =>
    cases n with
    | zero =>
      rw [panes, gapFee_rows]
      simpa [energy] using pane_le b hh g (p.1 0) (p.2 0)
    | succ n =>
      rw [panes, gapFee_rows, gapFee_prod, energy_cons, add_div]
      exact add_le_add (pane_le b hh ..) (ih _)

private lemma deck_tail (hh : 0 < h) {n} {g : AddCommGroup X} {k : AddCommGroup Y}
    (q : Plan g k n) (p : Pos n) (e s : ℝ) {r} (hr : r = e • p) :
    ∀ d : Bin (Tile.curtain Y (0*e) (0*e)).gen.portLayout (q.tile r).gen.portLayout,
    let w := softness b d.dst h
    d.heat (Tile.curtain Y (0*e) (0*e)) (q.tile r) s b ≤
      w * Real.exp ((energy (e^2 * Real.log (Fintype.card X)) p / (2*h) - s) / w) := by
  subst r
  rw [zero_mul]
  intro d w
  have hw : 0 < w := softness_pos ..
  apply soft_le hw
  refine (heat_exp b h _ _ d s).trans (add_le_add ?_ ?_)
  · rw [← gapFee, fee_zero b hh, zero_div, Real.exp_zero]
  · refine Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hw.le)
    rw [← gapFee, Plan.tile, gapFee_rows]
    refine (panes_le b hh _ _).trans_eq ?_
    rw [q.energy_pos, energy_smul]
    unfold energy
    ring

end

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m} {n : ℕ}

namespace ColdModel

variable [Hot] (b : ColdModel m)
variable (d : Deck X Y n) {c : ℝ} (hc : X.HasRate c) (p : Course m n)
include hc

lemma tail_from (s : ℝ) {h : ℝ} (hh : 0 < h) :
    call (zeroPt ..) (b.onDeck d p) s ≤
      liftH (h * Real.exp ((energy c p.lim / (2*h) - s) / h)) := by
  let o := Track.curtainAt Y 0 0
  have e : b.legacy o = zeroPt b.C (b.row Y) := by
    rw [legacy_eq]
    exact (Track.lat_diag b.C (fun _ => 0) (.const _)).trans (Track.lat_wire_zero ..)
  let table := Board.box (b.series o) (b.series (d.play p))
  rw [← e]
  change call (b.legacy o) (b.legacy (d.play p)) s ≤ _
  have hv : vol (b.legacy o) = 0 := by
    rw [e]
    exact (show vol (zeroPt b.C (b.row Y)) = 0 from IsOrigin.vol_origin)
  rw [table.call_fee b.model s hv]
  have hw := table.tends_softness b.model hh.le
  have ht : Tendsto (fun i => energy (m.step i ^ 2 * Real.log (X.dim i)) (p.seq i)) m.U
      (𝓝 (energy c p.lim)) :=
    (hc.div_const 2).mul (tendsto_finsetSum _ (fun i _ =>
      ((p.b i).tends.pow 2).add ((p.t i).tends.pow 2)))
  refine (trim_mono (.of_forall fun j => ?_)).trans_eq
    (trim_tendsto_iff.mpr (hw.mul (((((ht.comp b.follows).div_const (2*h)).sub_const s).div
      hw hh.ne').rexp)))
  have z :
      ∀ a : Bin (o.tile j.1).gen.portLayout ((d.play p).tile j.1).gen.portLayout,
      let w := softness (b.model.W.bell j) a.dst h
      a.heat (o.tile j.1) ((d.play p).tile j.1) s (b.model.W.bell j) ≤
        w * Real.exp ((energy (m.step j.1 ^ 2 * Real.log (X.dim j.1)) (p.seq j.1) /
          (2*h) - s) / w) := by
    rw [Deck.play, Deck.Pick.tile_track]
    exact deck_tail _ hh _ _ _ _ (p.loc_eq _)
  exact z (table.bin _)

end ColdModel

/-- Finite-energy tail bound from finite hub. -/
def ExponentialCallBound {C : PriceSystem ι} {R : Reg ι} [Hot] (x y : Ground C R) (z : ℝ) : Prop :=
  ∀ (s : ℝ) {h : ℝ}, 0 < h → call x y s ≤ liftH (h * Real.exp ((z / (2*h) - s) / h))

namespace ExponentialCallBound

variable [Hot] {C : PriceSystem ι} {R : Reg ι} {x y : Ground C R} {z : ℝ}

lemma decay (h : ExponentialCallBound x y z) (hz : 0 ≤ z) {s : ℝ} (hs : 0 ≤ s) :
    call x y s ≤ liftH (2 * Real.sqrt z * Real.exp (-s / Real.sqrt z)) := by
  have hl : call x y s ∈ HeightGroup.legal :=
    HeightGroup.legal.sub_mem (IsOrigin.vol_mem (o := zeroPt ..) _)
      (IsOrigin.vol_mem (o := zeroPt ..) _)
  obtain ⟨a,e⟩ := HeightGroup.range_between (r := 0)
    hl (by simpa using call_nonneg x y s) (h s zero_lt_one)
  rw [← e,liftH_le]
  exact exp_tail hz hs (fun _ hd => liftH_le.mp (e.trans_le (h s hd)))

lemma zero (h : ExponentialCallBound x y 0) (e : vol x = vol y) : y = x :=
  eq_of_call_zero e (by simpa using h.decay le_rfl (s := 0) le_rfl)

lemma thin (h : ExponentialCallBound x y z) : Thin x y := by
  refine ⟨fun s => Real.exp (z / 2) * Real.exp (-1 * s),
    (integrableOn_exp_mul_Ioi (by norm_num) 0).integrable.const_mul _, fun s _ => ?_⟩
  simpa [← Real.exp_add, sub_eq_add_neg] using h s zero_lt_one

end ExponentialCallBound

namespace ColdModel
variable [Hot] [PresentationLaws] (b : ColdModel m)
variable (d : Deck X Y n) {c : ℝ} (hc : X.HasRate c)
include hc

lemma onDeck_zero : b.onDeck d (.fixed 0) = zeroPt .. := by
  have h : ExponentialCallBound (zeroPt ..) (b.onDeck d (.fixed 0))
      (energy c (Course.fixed (m := m) 0).lim) := b.tail_from d hc _
  rw [Course.lim_fixed,energy_zero] at h
  exact h.zero (IsOrigin.vol_origin.trans (b.vol_onDeck ..).symm)

namespace RealizesProfiles
variable {b} {v : ι → Tensor.Flat.Profile} (hb : b.RealizesProfiles v)
include hb

lemma skid (p q : Course m n) :
    ExponentialCallBound (b.onDeck d p) (b.onDeck d q) (energy c (q.lim - p.lim)) := by
  let x : Course m n := ⟨fun i => (2:ℝ) • p.seq i,
    Course.cap_of_tends (tendsto_const_nhds.smul p.tends)⟩
  let y : Course m n := ⟨fun i => (2:ℝ) • (q.seq i - p.seq i),
    Course.cap_of_tends (tendsto_const_nhds.smul (q.tends.sub p.tends))⟩
  have k : y.lim = (2:ℝ) • (q.lim - p.lim) :=
    y.eq_lim (tendsto_const_nhds.smul (q.tends.sub p.tends))
  let t := Fraction.fixed (m := m) CAT.halfTime
  have mp : x.slide (.fixed 0) t = p := by
    apply Course.ext; intro i
    norm_num [t,x,smul_smul]
  have mq : x.slide y t = q := by
    apply Course.ext; intro i
    norm_num [t,x,y,smul_smul]
  intro s h hh
  have l := hb.convex_call d d x (.fixed 0) x y CAT.halfTime 0 (2*s)
  rw [mp, mq, CAT.coe_halfTime, mul_zero, zero_add,
    show 1/2*(2*s) = s by ring, call_zero, gap_self, mul_zero, zero_add,
    b.onDeck_zero d hc] at l
  have hn : 0 ≤ algebraMap ℝ (OAI.Analysis.RealGerm b.C.ultra) (1/2) := by
    rw [← map_zero (algebraMap ℝ _)]
    exact strictMono_liftH.monotone (by norm_num)
  refine (l.trans (mul_le_mul_of_nonneg_left
    (b.tail_from d hc y _ (mul_pos zero_lt_two hh)) hn)).trans_eq ?_
  rw [k, energy_smul]
  have e (z : ℝ) : (2^2*z / (2*(2*h)) - 2*s) / (2*h) = (z / (2*h) - s) / h := by ring
  rw [e]
  change algebraMap ℝ _ _ * algebraMap ℝ _ _ = algebraMap ℝ _ _
  rw [← map_mul]
  congr 1; ring

lemma frame (p : Course m n) : b.screen.InFrame (d.play p) := by
  change Same (zeroPt b.C (b.row Y)) (b.onDeck d p)
  rw [← b.onDeck_zero d hc]
  exact ⟨(hb.skid d hc _ _).thin, (hb.skid d hc _ _).thin⟩

lemma val_image (p : Course m n) : (b.image d p).val = b.onDeck d p :=
  (hb.frame d hc p).val

lemma eq_lim {p q : Course m n} (h : p.lim = q.lim) :
    b.onDeck d p = b.onDeck d q := by
  have h' := hb.skid d hc q p
  rw [h, sub_self, energy_zero] at h'
  exact h'.zero (by rw [vol_onDeck, vol_onDeck])

end RealizesProfiles
end ColdModel
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
