module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Gateway
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Safe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Volumes
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Setup and working slots for synthesis
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo}

/-- Context of angular synthesis. -/
structure Setup (F : Surface K S) (C : Climate S) (f : Frame c K) : Prop where
  big : c.Big
  ready : Ready c.m F C
  good : f.Good F C

/-- Working band. -/
structure Venue (F : Surface K S) (C : Climate S) (f : Frame c K) (b : Band) : Prop
    extends Setup F C f where
  fits : FitsBand c.T b

def Radius (c : Tempo) (R : ℝ) : Prop := R ∈ Set.Icc 1 (exp c.T)

variable {F : Surface K S} {C : Climate S} {f : Frame c K} {b : Band} {R : ℝ}

lemma Radius.lower (h : Radius c R) : 1 ≤ R := h.1
lemma Radius.upper (h : Radius c R) : R ≤ exp c.T := h.2
lemma Radius.pos (h : Radius c R) : 0 < R := one_pos.trans_le h.lower

namespace Setup

variable (h : Setup F C f)
include h

lemma venue (hb : FitsBand c.T b) : Venue F C f b := ⟨h,hb⟩

lemma slot : F.SlotLaw := h.ready.sound.toSlotLaw

lemma climate : C.Valid := h.ready.climate

lemma mass (hb : b.Good) (s : Side) : (f.X s b).mass = b.m := h.good.pooled.mass hb s


lemma reg (hb : b.Good) (s : Side) : (f.X s b).Regular := (h.good.energy _ _ hb).1

lemma active (hb : b.Good) (s : Side) : (f.X s b).Active :=
  ⟨h.reg hb s, (h.mass hb s).trans_gt hb.mp⟩

lemma panes (hb : b.Good) (s : Side) :
    ∀ i, ((f.pix s b).shape i).Regular := (h.good.budget _ _ hb).1

lemma rank (hb : b.Good) (s : Side) : (F.slot (f.X s b)).rank = 1 :=
  (h.slot.slot_rank _).mpr (h.active hb s).pos

lemma slope (hb : b.Good) (s : Side) :
    Slope (F.fee (f.X s b)) (b.vol s * c.rate b 0) where
  rank := h.rank hb s
  nonneg := mul_nonneg (hb.vol_pos s).le (c.rate_pos hb le_rfl).le
  bound x := by
    rw [h.slot.fee_total (h.reg hb s)]
    exact h.good.slope s b hb x

end Setup
namespace Venue

variable (v : Venue F C f b)
include v

lemma band : b.Good := v.fits.toGood

lemma slopeR (s : Side) (hr : Radius c R) : Slope (F.fee (f.X s b)) (b.vol s * c.rate b R) :=
  (v.slope v.band s).mono (mul_le_mul_of_nonneg_left
    (c.rate_mono v.band le_rfl hr.pos.le) (v.band.vol_pos _).le)

lemma cash (s : Side) (hr : Radius c R) :
    10 ^ 30 ≤ c.M ∧ c.M ≤ c.rate b R ∧ R ≤ c.rate b R ∧
      c.rate b 0 ≤ c.rate b R ∧ 0 < c.rate b 0 ∧ 0 < b.vol s ∧
      (F.fee (f.X s b)).total ≤ b.vol s * c.rate b 0 := by
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := v.big.finance v.band s hr.pos.le
  exact ⟨e₁,e₂,e₃,e₄,e₅,e₆,(v.slope v.band s).total_le⟩

end Venue

/-- Synthesis target; use `ε = 0` for pads and `p.error` for tags.
Leaves some radius room. -/
def Frame.Target (f : Frame c K) (F : Surface K S) (s : Side) (b : Band) (ε R : ℝ)
    {A} (x : (F.slot (f.X s b)).Flag A) : Prop :=
  Proxy (F.fee _) x (R/4) (b.vol s * c.rate b R ^ 10000) (c.M ^ 10000 * (ε + R⁻¹))



namespace Frame

/-- Target for a pixelwise port reading in a passive extension. -/
def Reads (f : Frame c K) (F : Surface K S) (C : Climate S) (s : Side) (b : Band)
    (p : c.Plan) (R t : ℝ) (spool : Alphabet) {A B}
    (reading : f.Pane s b → Port A B) : Prop :=
  f.Target F s b p.error R ((F.slot _).run (.left _ spool) ((f.pix s b).paint F
    (fun i ↦ C.tag (reading i) t)))

/-- Synthesis goal in one frame, both sides (independent passive extensions).
These are the deep readings of `Tiles.DeepKit`, leaving side assignment free. -/
structure Deep (f : Frame c K) (F : Surface K S) (C : Climate S) : Prop where
  positive (p : c.Plan) (hp : p.Deep) :
    ∃ (O spool : Alphabet), bulk O ≤ c.k*c.T ∧
      ∀ (θ : Fin p.J → ℝ), (∀ j, p.N * |θ j| ≤ p.n * exp (-(c.k:ℝ) * c.T)) →
      ∀ (b : Band), FitsBand c.T b → ∀ R, Radius c R →
      ∃ offset : f.Pane f.positive b → O → Fin p.J → ℝ,
        f.Reads F C f.positive b p R p.u spool
          (fun i => Stage.read p.n p.N (f.v _ _ i) θ O (offset i))
  negative (p : c.Plan) (hp : p.Deep) (V : Alphabet) (u : V → ℝ)
      (hn : Negative c.k c.T p.N p.J V u) :
    ∃ spool, ∀ (b : Band), FitsBand c.T b → ∀ R, Radius c R →
      f.Reads F C f.positive.flip b p R (-p.u) spool
        (fun i => Stage.hide V p.n (f.v _ _ i) u)

end Frame

lemma deep_one (h : c.Big) {n N J : ℕ} (hp : DeepRange c.k c.T n N J) :
    DeepRange 1 c.T n N J :=
  have hle : (↑(1:ℕ):ℝ)*c.T ≤ c.k*c.T :=
    mul_le_mul_of_nonneg_right (by simpa using h.k_one) h.Tpos.le
  { hp with ylarge := hle.trans hp.ylarge, large := hle.trans hp.large }

lemma deep_neZero {n N J : ℕ} (hp : DeepRange c.k c.T n N J) : NeZero N := by
  obtain ⟨_, rfl⟩ := hp.power
  infer_instance

def Tempo.Big.plan (h : c.Big) {n N J : ℕ} [NeZero n] [NeZero N]
    (hp : DeepRange c.k c.T n N J) : c.Plan where
  n := n
  N := N
  J := J
  ok := deep_one h hp

lemma Venue.stub (v : Venue F C f b) {s : Side} {ε R : ℝ}
    {A} {x : (F.slot (f.X s b)).Flag A}
    (hr : Radius c R) (he : 0 ≤ ε) (ht : f.Target F s b ε R x) :
    ∃ y, (y : (F.slot (f.X s b)).Flag A).InRange (-R) R ∧
      (F.fee _).toll R y ≤ ↑(b.cost s c.k R) ∧ dist x y ≤ c.k * (ε + R⁻¹) := by
  obtain ⟨y, ya, yb, yc⟩ := ht
  have hv := v.cash s hr
  have hR := hr.pos
  refine ⟨_, ya.mono (by linarith) (by linarith), ?_, yc.trans ?_⟩
  · rw [Fee.toll]
    refine (add_le_add_left yb _).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    tropical [hv,hR,v.big.cost_k v.band s hR.le]
  · tropical [c.cast_k,hv,hR,he]

namespace Frame

variable {M : Mission} {L : Stage M} {d m : ℕ} {T : ℝ}

lemma Deep.tiles
    (h : Setup L.F L.C (tiles L d m T)) (g : (tiles L d m T).Deep L.F L.C) :
    L.DeepKit (Tempo.k ⟨d,M.r,m,T⟩) T where
  positive n N J _ _ hp := by
    let p := h.big.plan hp
    obtain ⟨O,W,hO,hW⟩ := g.positive p hp
    refine ⟨O,W,hO,fun θ hθ b hb R hr ↦ ?_⟩
    obtain ⟨o,z⟩ := hW θ hθ b hb R hr
    exact ⟨o, (h.venue hb).stub hr (p.error_pos h.big.T_one).le z⟩
  negative n N J _ hp V u hn := by
    have := deep_neZero (c := ⟨d,M.r,m,T⟩) hp
    let p := h.big.plan hp
    obtain ⟨W,hW⟩ := g.negative p hp V u hn
    refine ⟨W,fun b hb R hr ↦ ?_⟩
    simp only [Synth, ite_true, neg_div]
    exact (h.venue hb).stub hr (p.error_pos h.big.T_one).le (hW b hb R hr)

end Frame
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
