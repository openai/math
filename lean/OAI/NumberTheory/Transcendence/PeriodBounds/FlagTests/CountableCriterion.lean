module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CoordinateTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateIdentification
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.RationalPositivity
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Balance

/-!
# A countable criterion

Adapts Conjecture.Template.Width (particularly Dense,Probes).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation ShiftedLattice GHZ.Apartment Screen Filter Topology
open Tensor.Flat

variable [ColdSwitchLaws] [Slate] {ι : Type}

namespace PairingV

variable {C : PriceSystem ι} {v : ι → Profile} {n : ColdModel C.mood}
variable {X : Safe C.mood} {x y : Track X}

lemma warm_bids (h : PairingV C n v)
    (fx : ColdFrame n x) (fy : ColdFrame n y)
    (a : Booth x y) {s : ι → ℝ} {r} (hs : Tendsto s C.U (𝓝 r)) :
    Tendsto (fun i => a.quoteAt i (C.wheel i) (s i)) C.U
      (𝓝 (call ((live C).view x) ((live C).view y) r)) :=
  OAI.Analysis.trim_tendsto_iff.mp (((h.live_frame fx).call (h.live_frame fy) r).trans
    (a.call_bid C hs (fx.lit.vol_showOn (live C)))).symm

omit [Slate] in
lemma snow_bids (h : PairingV C n v)
    (fx : ColdFrame n x) (fy : ColdFrame n y)
    (a : Booth x y) {s : ι → ℝ} {r} (hs : Tendsto s C.U (𝓝 r)) :
    Tendsto (fun i => a.ice (v i) i (C.side i) (s i)) C.U
      (𝓝 (call (n.screen.view x) (n.screen.view y) r)) := by
  rw [← h.side]
  exact cold_bids h.toRealizesProfiles fx.lit fy.lit fx.frame fy.frame a hs

end PairingV

namespace Trial

variable (L : ℕ) [Fact L.Prime]

section
variable {m : ValuedScale ι}

abbrev ink (m : ValuedScale ι) (r : Rate) : Color (reg L m r) :=
  fun i => op L r (m.step i)

omit [Slate] in
lemma d_test {s : Screen m} (g : s.Shiny) (ha : m.fire.Allows L)
    (r : Rate) (b u t : ℝ) :
    dist (s.view (test L _ r b u)) (s.view (test L _ r b t)) ^ 2 =
      rate L r / 2 * (u-t)^2 := by
  refine (g.single_iso (warm L ha r) (ink L m r) (b,u) (b,t)).trans ?_
  rw [Tent.area_d, ← (hasRate L m r).rate]
  simp

omit [Slate] in
lemma coldFrame (ha : m.fire.Allows L) {n : ColdModel m} {v}
    (h : n.RealizesProfiles v) (r b t) :
    ColdFrame n (test L m r b t) :=
  h.frost (warm L ha r) (Deck.plays_solo _ (ink L m r) (b,t))

end

variable {C : PriceSystem ι} (ha : C.fire.Allows L) {v} {n : ColdModel C.mood}
variable (h : PairingV C n v)
include ha h

private lemma via_porch (f : Metric L C ∨ Costs L C n) : FlagTemplateLaws C := by
  have hl : 1 < L := (Fact.out : L.Prime).one_lt
  let r : Rate := ⟨1, one_pos⟩
  refine RationalTests.MarkedLines.rationalPositivity_holds.2 h ha hl (g := ink L _ r) (warm L ha r) ?_ ?_
  · rw [(hasRate ..).rate]
    exact mul_pos (by exact_mod_cast r.property) (Real.log_pos (by exact_mod_cast hl))
  · rcases f with f|f
    · exact .inl fun _ _ _ => (f ..).trans (by rw [← (hasRate L C.mood r).rate])
    · exact .inr (f r)

lemma league_of_metric (f : Metric L C) : FlagTemplateLaws C := via_porch L ha h (.inl f)

lemma costs : Costs L C n ↔ FlagTemplateLaws C := by
  constructor
  · exact fun f => via_porch L ha h (.inr f)
  · intro g r b u t s
    exact congrFun (h.calls (h.shiny g) (warm L ha r)
      (Deck.plays_solo _ (ink L _ r) (b,u)) (Deck.plays_solo _ _ (b,t))).symm _

lemma pass : VaryingTestConvergence L C v ↔ FlagTemplateLaws C := by
  rw [← costs L ha h]
  have a (r : Rate) (b u t s : ℚ) :=
    (h.snow_bids (coldFrame L ha h.toRealizesProfiles r b u) (coldFrame L ha h.toRealizesProfiles r b t)
        (.zero ..) (tendsto_const_nhds (x := (s:ℝ)))).sub
      (h.warm_bids (coldFrame L ha h.toRealizesProfiles r b u) (coldFrame L ha h.toRealizesProfiles r b t)
        (.zero ..) (tendsto_const_nhds (x := (s:ℝ))))
  constructor
  · intro f r b u t s
    exact sub_eq_zero.mp (tendsto_nhds_unique (a r b u t s) (f (r,b,u,t,s)))
  · rintro f ⟨r,b,u,t,s⟩
    rw [← sub_eq_zero.mpr (f r b u t s)]
    exact a r b u t s

lemma coordinateTestBounds : VaryingTestBounds L C n v where
  frame r b t :=
    ⟨(coldFrame L ha h.toRealizesProfiles r b t).frame, h.live_frame (coldFrame L ha h.toRealizesProfiles r b t)⟩
  metric := ⟨league_of_metric L ha h, fun g _ _ _ _ => d_test L (h.shiny g) ha ..⟩
  costs := costs L ha h
  pass := pass L ha h

end Trial

lemma Trial.bank (L : ℕ) [Fact L.Prime] {m : ValuedScale ι} (ha : m.fire.Allows L)
    {n : ColdModel m} {v} (h : n.RealizesProfiles v)
    {p v'} (k : PairingV n.C p v') : FlagTemplateLaws n.C :=
  Trial.league_of_metric L ha.pos k (fun r b u t => Trial.d_test L h.shiny ha r b u t)

theorem CoordinateTestLaws.of_prerequisites : CoordinateTestLaws where
  kiln := inferInstance
  coordinateTestBounds L _ _ _ ha _ _ h := { Trial.coordinateTestBounds L ha h.V with }
  axis X g := by
    refine ⟨Deck.one X g, fun b t => ?_⟩
    obtain ⟨x,e⟩ := Deck.plays_one X g b t
    exact ⟨_,x,one_lim ..,e⟩
  bank L _ _ _ ha _ _ h _ _ k := Trial.bank L ha h.V k.V

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
