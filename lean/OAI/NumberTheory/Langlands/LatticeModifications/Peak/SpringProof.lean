module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.SourceSpring
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Solar
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Sales
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Padded
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Recipe.Valid.Rates
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Walk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Fixed current price by Hero-issued payments

P4 `peak:tester`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable {b : v.FareTag} {m : v.Years → Marker} {Y : v.Years → Tokens}

private lemma Post.walk (p : v.Post b m Y) (h : v.priced b) : Walk v.wide b.width Y :=
  ⟨⟨Approaches.congr h (p.width.mono fun _ e => e.symm), p.allowed, p.trim⟩,
    p.ink.mono fun _ e => e.1⟩

private lemma Post.mark (p : v.Post b m Y) (h : v.priced b) (w : v.F.White b.width) :
    OrdMark v.st b.width Y m where
  allowed := p.allowed
  white := w
  marked := p.ink.mono fun _ e => ⟨e.2.1,e.2.2.1.1⟩
  gate := p.ink.mono fun _ e => e.2.2.2
  trim := p.trim
  plain := (p.walk h).plain
  width := by
    have r := (p.walk h).width
    refine ⟨r.supports, r.current, r.le, fun c i e => ?_⟩
    rw [show v.st.pad = 0 from rfl, add_zero]
    exact (tendsto_pi_nhds.mp r.tendsto c).eventually_mem (ge_mem_nhds (lt_add_of_pos_right _ e))

variable {u : v.Pick} {j : Month P u} (h : j.Valid) {δ : v.Noise} {g : TokensBid Y}

include h in
private theorem mic [WageKit] (hero : j.Hero) (z : v.head.Live b) (up : b.yaw.2 = 0)
    (o : OrdMark v.st b.width Y m) (pg : P.GoodBid b δ u g) (q : v.Quiet m δ) :
    let r := j.recipe v.sky
    let d := v.horizon b.yaw
    ∀ i A B n, j.q.Post i A n → j.q.Post (i+r.aperture d) B n →
      Annual.Later v.wide A Y B n →
        j.q.CoinMic (coins g) (r.aperture d) (r.fee d) i A B n := by
  intro r d
  have z' : v.head.live b.width (v.m.climb b.yaw.1) := by
    rw [show v.m.climb b.yaw.1 = b.yaw from Prod.ext rfl up.symm]
    exact z
  have high : (P.office u).duo.hi b.yaw = j.q.plate b.yaw.1.drift 0 := by
    have e := (h.high b.yaw.1.drift b.yaw.2).symm
    unfold Month.high at e
    rw [show j.fee b.yaw.2 = 0 by rw [up,map_zero]] at e
    exact e
  have valid : ∀ᶠ y in v.st.U.f, (B.bench y.2).rank (g y).aux = 1 ∧
      (g y).valid (P.lamp u y) ((P.office u).duo.hi b.yaw y (Y y)) :=
    Filter.Eventually.mono pg fun _ e => ⟨e.2.1.1,e.1⟩
  have loss : Tendsto (fun y => (g y).loss (P.lamp u y) ((P.office u).duo.hi b.yaw y (Y y)) /
      v.st.unit m y) v.st.U.f (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (q u)
      (.of_forall fun y => div_nonneg ((P.lamp u y).ν_nonneg _) (v.st.unit_pos m y).le)
      (Filter.Eventually.mono pg fun y e =>
        div_le_div_of_nonneg_right e.2.2 (v.st.unit_pos m y).le)
  rw [high] at valid loss
  have fee : r.fee d = 0 := by
    change j.fee b.yaw.2 = 0
    rw [up,map_zero]
  rw [fee]
  exact (WageKit.ledger h.ready).mic
    ((hero.floats.and valid).mono fun _ e => e.1 _ e.2.1)
    (Filter.Eventually.mono pg fun _ e => e.2.1)
    (hero.reads b.width b.yaw.1 z' Y m o (fun y => (g y).toShave) valid loss)

include h in
private lemma cut (i c) :
    let r := j.recipe v.sky
    (P.cloud u).cut i c = j.q.plate (r.aperture i) (r.due i c) :=
  (h.cut v.sky i c).symm

/-- Put the mic and the sky recipe together. On a clear context, mic carry is exactly
vanishing coin-pay cost on high (fee) and low (adjusted due). On bright, exact mono
criterion also applies. -/
private theorem source [WageKit]
    (ground : a.Ground n) (iss : a.Issued) (veh : a.Vehicle)
    (pr : v.priced b) (z : v.head.Live b) (up : b.yaw.2 = 0)
    (quiet : v.Quiet m δ) : P.Spring m b δ := by
  let d := v.horizon b.yaw
  have w := (veh.bond.basic.heading.bright z).1
  have bright : v.bright b.width d := (v.horizon_bright ..).mpr z
  have clear := bright.clear ground.mount
  constructor
  · intro Y u p
    have h := ground.month u
    have s := h.recipe v.sky ground.lanes ground.mount
    have g := s.free h.ready clear false Y m (widen_ord (p.mark pr w))
    change ∀ᶠ y in v.st.U.f, (P.lamp u y).Free ((P.cloud u).cut d false y (Y y))
    rw [cut h]
    exact g
  · intro Y u g p pg x i A k hx mark f
    let j := a.month u
    let r := j.recipe v.sky
    let B := fun y => A y ∪ Y y
    have h : j.Valid := ground.month u
    have s : r.Valid v.sky.head := h.recipe v.sky ground.lanes ground.mount
    have hy := hx.add clear
    have mark' : OrdMark v.wide (x+b.width) B k := mark.merge v.mild.union (p.walk pr) f
    have coin := mic h (iss.hero u) z up (p.mark pr w) pg quiet
      (r.aperture i) A B k (s.post hx mark) (s.post hy mark') ⟨f,.of_forall fun _ => rfl⟩
    constructor
    · intro c
      have v' := s.due h.ready hy c
      rw [r.due_add] at v'
      change Small v.wide (P.lamp u) k (fun y =>
        CoinFail ((P.cloud u).cut i c) ((P.cloud u).cut (i+d) c) (coins g y) (A y))
      rw [cut h,cut h,r.due_add]
      exact coin.carry _ (s.due h.ready hx c) v'
    · intro e
      have v' := s.fee_live (e.add ground.mount bright) mark'.toMark
      rw [map_add,map_add] at v'
      have low (a) : (P.cloud u).cut a true = j.q.lo (r.aperture a) (r.fee a) :=
        cut h a true
      change Small v.wide (P.lamp u) k (fun y =>
        CoinSlack ((P.cloud u).cut i false) ((P.cloud u).cut i true)
          ((P.cloud u).cut (i+d) true) (coins g y) (A y))
      rw [low,low,map_add,map_add,cut h]
      exact coin.mono _ (s.fee_live e mark.toMark) v'

end Arena

theorem spring [WageKit] : SpringLaw where
  spring g i v _ _ _ := Arena.source g i v

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
