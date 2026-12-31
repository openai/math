module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Active
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Reel.Good.Transmission
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Cylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.WinMove

/-!
# Conclusion under upper-layer hypotheses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

/-- Per-base ingredients. -/
structure Fuel (C : Base) : Prop where
  co : C.R.Coherent
  cp : C.R.Complete
  spec p : (C.prime p).canSpec.Good
  weight p : (C.prime p).weight = 1
  neutral : C.R.NeutralTensor
  pal : Palettes.Ready C.pal {⊥}
  grouping : C.R.Grouping
  eval : C.R.GroupingEval
  signal : Signal C
  closes {s : Spindle C.R} : s.Valid C.pal {⊥} 1 → s.Closes C.pal {⊥} 1

structure Takeoff : Prop where
  fuel (C : Base) [C.Valid] : Fuel C
  relay {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
      [∀ i, (A i).Valid] [B.Valid] (r : Base.Relay U A B) :
    Slides r ∧ ClearRain r

theorem Scene.polished (b : Fuel B) {s : Scene r n} (h : s.final.Valid B.pal {⊥} 1) :
    ∃ t : s.Trim, s.Polished t := by
  let t := s.final.complete B.P 1
  have hc := b.closes h
  exact ⟨⟨t.S, t.ev, t.res, t.radT, t.radS, t.cross⟩, hc.valid.toLaws,
    (fun _ _ _ _ _ => rfl), (fun hw D => (hc.ev D hw).symm)⟩

theorem conclude [Avg.HubAPI] [EpochAmplification] [GoodModelAPI] (k : Takeoff) :
    API where
  grade {I A} U V B S _ _ r hv hs := by
    have a i := k.fuel (A i)
    have b := k.fuel B
    let := fun i => (a i).co
    let := fun i => (a i).cp
    let := fun i => (a i).spec
    let := fun i => (a i).neutral
    let := b.co
    let := b.cp
    let := b.grouping
    let := b.eval
    have w (i : I) : ∃ e : Warp (V i), (V i).Good → e.Good := by
      let : ∀ p, ((A i).P.spec p).Good := (a i).spec
      exact Cylinder.warp (a i).pal _
    choose e he using w
    let R : Reel r S := ⟨e⟩
    have g : R.Good := ⟨hs, hv.mono he⟩
    have h : R.scene.Departed :=
      ⟨g.entered, fun i => (a i).weight, b.weight, (k.relay r).2⟩
    obtain ⟨t, ht⟩ := Scene.polished b (h.final_valid b.signal)
    exact ⟨R.target t, g.transmission ht (k.relay r).1 h.rain h.weight h.tests, g.translates⟩

theorem takeoff [HaveSpindle] [HaveCanSpec] [HaveHorizonFrob] [LimitSpecAPI] [GoodModelAPI]
    (kg : ∀ R : Arith, R.GroupingKit)
    (off : ∀ (B : Base) [B.Valid] (s : Spindle B.R),
      s.Valid B.pal {⊥} 1 → s.Closes B.pal {⊥} 1) :
    Takeoff where
  fuel B _ := {
    co := inferInstance
    cp := inferInstance
    spec _ := inferInstance
    weight := B.weight_prime
    neutral := inferInstance
    pal := ⟨rfl, fun _ _ => HaveCanSpec.good _⟩
    grouping := inferInstance
    eval := inferInstance
    signal := {
      grouping := {
        good := Base.Regular.pal_good B ⊥ HaveCanSpec.good
        valid := B.valid_P
        groups p := (B.groups_prime ⊥ p).canSpec
      }
      valid := B.valid_artin ⊥
      horizon := B.horizon_artin ⊥
      stamp := exists_spindle B
    }
    closes := off B _
  }
  relay {I U A B} _ _ r := by
    constructor
    · intro _ _ q p _ _ _ _ _ _ x
      exact ((r.prime p).win_push_slide q _ _ _ _ x).symm
    · intro p _ _ q x y hc ht
      exact LimitSpecAPI.tight (r.prime p) (fun i => ((A i).prime p).canSpec)
        (B.prime p).canSpec q hc ht

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
