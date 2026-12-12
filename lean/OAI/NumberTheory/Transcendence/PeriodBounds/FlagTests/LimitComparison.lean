module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FiniteComparison
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Metric

/-!
# Limit comparison

Adapts Conjecture.Template.Close.PeriodDetection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis Filter Topology

namespace VaryingThermalComparison.Sail

variable {ι : Type} {C : PriceSystem ι} {P : VaryingThermalComparison C}
variable {X : Safe C.mood} (x y : P.Sail X)

variable [Hot] [PresentationLaws]

lemma vol_warm : vol x.warm = 0 := by
  rw [warm, Track.vol_lat]
  have h (i) : (C.wheel i).vol (x.hot.tile i).gen + (x.hot.tile i).pay = 0 :=
    (x.shines i (P.σ i)).vol _ (.refl _)
  simp [h]

lemma vol_cold : vol x.cold = 0 := by
  rw [cold, ColdModel.showAt, Track.vol_lat]
  have h (p) : let z := (P.b.send P.τ x.data).tile p
               (P.b.C.wheel p).vol z.gen + z.pay = 0 :=
    (x.shines p.1 (P.τ p)).vol _ (AsWide.arch _)
  simp [h]

lemma warmBid (a : Booth x.data y.data) (s) :
    call x.warm y.warm s =
      trim C.ultra (fun i => bid (x.hot.tile i) (y.hot.tile i) (a.bin i) s (C.wheel i)) :=
  (show Booth x.hot y.hot from ⟨a.bin,a.rad,a.sites⟩).call_bid C tendsto_const_nhds x.vol_warm

lemma coldBid (a : Booth x.data y.data) (s) :
    call x.cold y.cold s =
      trim P.b.U (fun p =>
        bid (voyage (P.τ p) (x.data.tile p.1)) (voyage (P.τ p) (y.data.tile p.1))
          (a.bin p.1) s (P.b.C.wheel p)) :=
  (show Booth (P.b.send P.τ x.data) (P.b.send P.τ y.data) from
    ⟨fun p => a.bin p.1,(a.play P.b.screen).rad,(a.play P.b.screen).sites⟩).call_bid
    P.b.C tendsto_const_nhds x.vol_cold

lemma scored (a : Booth x.data y.data) (s) :
    call x.cold y.cold s =
      trim P.b.U (fun p => a.ice (P.v p.1) p.1 (C.side p.1) s) := by
  rw [← P.side]
  exact P.melts.call_showAt (x := x.data) (y := y.data) (s := fun _ => s)
    x.field y.field a x.vol_cold tendsto_const_nhds

@[implicit_reducible]
def ofLit (P : VaryingThermalComparison C) {x : Track X} (h : x.NormalizedTrack) : P.Sail X :=
  ⟨x, fun i j k => (bot_le : ⊥ ≤ P.R i) ((h i).rat j k), fun i => (h i).shines⟩

omit [Hot] [PresentationLaws] in
lemma ofLit_warm (P : VaryingThermalComparison C) {x : Track X} (h : x.NormalizedTrack) :
    (ofLit P h).warm = x.lat C := by
  rw [warm]
  congr 1
  ext i
  exact voyage_rat _ (h i).rat

omit [Hot] [PresentationLaws] in
lemma ofLit_cold (P : VaryingThermalComparison C) {x : Track X} (h : x.NormalizedTrack) :
    (ofLit P h).cold = P.b.screen.display x := by
  rw [cold, ColdModel.showAt, Screen.display, Track.showOn]
  congr 1
  ext p
  exact voyage_rat _ (h p.1).rat

variable [Slate]

lemma dominate (s r) :
    call x.cold y.cold s ≤ liftH r →
    call x.warm y.warm s ≤ liftH r := by
  let a := Booth.zero x.data y.data
  rw [x.scored y a, x.warmBid y a]
  let f (i) := a.ice (P.v i) i (C.side i) s
  let e (i) := fluid C.fire (C.t i / 2 * Real.log 2)
  have ez : Tendsto e C.ultra (𝓝 0) := by
    unfold e fluid
    cases C.fire
    · simpa using! (C.t_zero.div_const 2).mul_const (Real.log 2)
    · exact tendsto_const_nhds
  intro k
  apply le_trans (b := trim C.ultra (fun i => f i + e i))
  · apply trim_mono
    filter_upwards [P.skirt] with i h
    exact (h.canopy (P.tight i) (x.field i) (y.field i) (x.shines i) (y.shines i)
      (a.bin i) s).switch
  · rw [trim_add,trim_tendsto_iff.mpr ez,map_zero,add_zero,
      ← show trim C.ultra _ = liftH r from trim_const ..]
    apply trim_le_iff.mpr
    rw [← show trim P.b.U _ = liftH r from trim_const ..] at k
    intro c hc
    exact (P.b.eventually_iff.mp (trim_le_iff.mp k c hc)).mono fun _ hi => hi.exists.choose_spec

lemma order : x.cold ≤ y.cold → x.warm ≤ y.warm := by
  simpa only [call_zero,map_zero,gap_le_zero] using y.dominate x 0 0

lemma thin : Thin x.cold y.cold → Thin x.warm y.warm :=
  fun ⟨f,h,k⟩ => ⟨f,h,fun r hr => x.dominate y r _ (k r hr)⟩

lemma frame : Same (zeroPt P.b.C _) x.cold → Same (zeroPt C X) x.warm := by
  have h : (Track.wireAt X 0).NormalizedTrack := Track.lit_wire X _ _
  let o := ofLit P h
  rw [← show o.warm = _ from (ofLit_warm P h).trans (Track.lat_wire_zero ..),
      ← show o.cold = zeroPt P.b.C (P.b.row X) from (ofLit_cold P h).trans (Track.showOn_wire_zero ..)]
  exact fun k => ⟨o.thin x k.1,x.thin o k.2⟩

lemma contract (h k c d) :
    call (⟨x.warm,h⟩ : Room C X) ⟨y.warm,k⟩ ≤
      call (⟨x.cold,c⟩ : Room P.b.C (P.b.row X)) ⟨y.cold,d⟩ := by
  intro r
  apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm C.ultra)).le_iff_le.mp
  rw [Component.liftH_call]
  apply x.dominate y
  rw [Component.liftH_call]

lemma shadow : Shadow x y where
  vol_warm := x.vol_warm
  vol_cold := x.vol_cold
  warm := x.warmBid y
  cold := x.coldBid y
  scored := x.scored y
  dominate := x.dominate y
  persist h := le_antisymm (x.order y h.le) (y.order x h.ge)
  frame := x.frame
  contract _ _ _ _ := GHZ.dist_le_of_call (contract _ _ _ _ _ _) (contract _ _ _ _ _ _)

end VaryingThermalComparison.Sail

namespace ThermalComparison

variable {ι : Type} {C : PriceSystem ι}

@[implicit_reducible]
def V (P : ThermalComparison C) : VaryingThermalComparison C :=
  { P with v := fun _ => P.v, tight := fun _ => P.tight, R := fun _ => P.R, melts := P.melts.V }

@[implicit_reducible]
def Sail.V {P : ThermalComparison C} {X} (x : P.Sail X) : P.V.Sail X := { x with }

end ThermalComparison

theorem ThermalComparisonLaws.of_prerequisites (hh : Hot) [PresentationLaws] [Slate] : ThermalComparisonLaws where
  hot := hh
  canopy _ hv _ _ _ hc _ _ _ _ _ hp hq hx hy := hc.canopy hv hp hq hx hy
  shadow _ _ x y := { x.V.shadow y.V with }
  wire _ _ _ _ _ := (gleam_wire ..).shines
  taps _ _ _ _ _ _ t := (t.gleams _).shines
  prod := Shines.prod
  rows := Shines.rows
  turn := Shines.turn
  paid o _ _ _ p := vol_paid p o
  frozen h _ _ _ _ _ hp hx := h.frost_shines hp hx

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
