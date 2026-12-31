module

public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion.Ridge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Lookout
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Crossing
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Align
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutGeometry

/-!
# Pressure from the summit band
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion

open Analysis.Langlands
open Literal Logic.Langlands.Pulse Real


private lemma tiny [Scope] {x : HR} (hx : 0 ≤ x) (h : Infinitesimal (x^2)) : Infinitesimal x := by
  rw [Infinitesimal,ltO_iff,abs_of_nonneg hx,abs_one]
  intro n
  have t := ltO_iff.mp h (n^2)
  rw [abs_one,abs_of_nonneg (sq_nonneg _),Nat.cast_pow,← mul_pow] at t
  nlinarith

private lemma tiny_gap [Scope] [Clock] {X : ∀ [Tick], Type*} [∀ [Tick], MetricSpace X]
    {x y : ∀ [Tick], X} (h : Infinitesimal (gap2 x y)) : Infinitesimal (gap x y) := by
  apply tiny (gap_nonneg ..)
  rwa [gap_sq _ _ ((moderate_gap ..).mpr h.limited.moderate)]

namespace Ridge

open ArithmeticGeometry.Langlands

variable [Scope] [Clock] {M : Mission} {L : ∀ [Tick], Stage M}
  {P T S prec cost amp : ∀ [Tick], ℝ}
  {W : ∀ [Tick], Pack.Box ℝ} {k : ℝ}
  {σ : ∀ [Tick], Sheet M} {V B : ∀ [Tick], Alphabet}
  {u : ∀ [Tick], V → ℝ} {low cash : ℝ}
  {a : ∀ [Tick], Setup σ V B}

variable (h : Ridge L P T S prec cost amp W k u low cash a)
include h

/-- Access at bands in range. -/
def Lit (_h : Ridge L P T S prec cost amp W k u low cash a) : Prop :=
  ∀ {c : ∀ [Tick], Band}, Docked S c →
    OpenBand a L M.d c ∧ Stroke.Lit L.C (a.probe L M.d c u)

variable {bot : ∀ [Tick], Bot L.toMill}

private lemma framed (e : Engine bot) (v : h.Lit) :
    Reel.Framed L.C (a.highReel L M.d bot (summit S)) h.ε :=
  (h.data.framed e h.alt.placed.toWindow (fun i => (v (h.alt.placed.row i)).1)
    h.trip.far h.gap h.pays).2

private lemma downhill {c : ∀ [Tick], Band} (hc : Neighbor T c) :
    Reel.Down L.C (a.highReel L M.d bot (summit S)) (a.probe L M.d c u) h.ε := by
  obtain ⟨g,Z,r,t⟩ := h.down hc
  refine ⟨g,Z,r, fun p zp good i j => ?_⟩
  exact h.data.probed (h.alt.locally hc).toWindow (h.alt.placed.row i).toWindow
    (t p zp good i) le_rfl j.isSome

variable [EN.PredictionResults]

private lemma send (e : Engine bot) (v : h.Lit) {c : ∀ [Tick], Band} (hc : Neighbor T c) :
    mist (ink a.D.f - ink a.D.l) ≤
      mist (dot ((L.atBand .low c).flag (a.highReel L M.d bot (summit S)).z)
        ((a.probe L M.d c u).flag L.C)) := by
  have f := h.framed e v
  have d := mist_mono (Reel.send_down e.works h.paper.world.climate h.data.good
    f.toRuns (v (h.alt.locally hc)).2 f.error_nonneg (h.downhill hc))
  have t : Infinitesimal (Nat.card (Axis M) * (2*h.ε)) :=
    (limited_natCast _).mul_infinitesimal ((limited_ofNat _).mul_infinitesimal h.tiny)
  rwa [mul_sub,f.level,map_sub,mist_zero.mpr t,sub_zero] at d

variable {A : ∀ [Tick], Alphabet}
  {p : ∀ [Tick], Port (V.prod σ.grid) A} {q : ∀ [Tick], Port A B}
  (eq : ∀ [Tick], a.input = p.trans q)

include eq

omit [EN.PredictionResults] in
private lemma veil {c : ∀ [Tick], Band} :
    (fun [Tick] => (L.slot .low c).run q (L.veil .low c amp p u)) =
      (fun [Tick] => a.raw L M.d c u) := by
  funext _
  rw [Stage.veil, ← Rack.run_trans, ← eq, ← h.same]
  rfl

private lemma lookout (e : Engine bot) (v : h.Lit) :
    Lookout T amp p u low cash q (a.highReel L M.d bot (summit S)) h.ε where
  drum := h.data.good
  budget := h.budget
  framed := h.framed e v
  err := h.tiny
  tall := h.alt.tall
  thin := by
    apply h.alt.crest
    pulse; exact ⟨rfl,fun i => (summit_good S).within i⟩
  watch c hc := by
    have b := h.alt.locally hc
    have g := (v b).2
    refine ⟨g.bench,_,g.cheap.tame,h.send e v hc,?_⟩
    intro cold
    constructor
    · exact h.floor.trans_eq (congrArg mist (h.data.prize b.toWindow u).symm)
    · rw [h.veil eq]
      exact tiny_gap (h.unit.mono (leO_of_le (gap2_nonneg ..) (h.data.raw b.toWindow u)))

lemma deposit [FrameAPI] (pressure : Pressure) (v : h.Lit) : Deposit L T amp p u low cash := by
  have w := h.paper.world
  obtain ⟨bot,e⟩ := pressure L.toMill w.works
  have vp := (h.lookout eq e v).voucher w h.stake.pos h.stake.cash
  have b := h.trip.big
  have r := h.bonus
  have s := h.stake
  intro _
  exact vp.deposit w b r s.pos s.cash

end Ridge
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Excursion
