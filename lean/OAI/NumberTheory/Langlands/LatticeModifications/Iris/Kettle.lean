module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Kindled
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.FlickerScore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid

/-!
# From scores to flares

Billing at receipts, and sufficient condition for the product limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Supply Peak Filter
open scoped Ac Topology ENNReal

variable {I : Type} {M : Machine I} {L : Lamps M} {R : Turret}

/-- Receipt-selected frame. -/
abbrev signed (P : Chromatic L R) (t : R.T) (X : I → Tokens) (k : ∀ i, Slip M i) :
    Frames L (R.M t) X :=
  fun i j b => (P t j b).signed i (X i) (k i)

variable {s : Station I} {x : Qty} {X : I → Tokens} {m : I → Marker}

theorem Node.auth {B : Kite.Provider M} (h : Node s x X m) (a : Anchor s L B) :
    ∃ k : ∀ i, Slip M i, Auth s X k :=
  a.wealth.auth <| h.approaches.le.mono fun _ e => h.white.nonneg.trans e

theorem amber_signed (P : Chromatic L R) (t : R.T) (X : I → Tokens)
    (hp : ∀ᶠ i in s.U.f, (X i).Plain) :
    ∃ k, Auth s X k ∧ signed P t X k = raw P t X := by
  have v (i) : (M.book i).Valid (X i) := grade_valid (M.R i) (X i)
  let k (i) : Slip M i := {
    root := X i
    rest := ∅
    fee := (M.bench i).F.map (M.book i).unit
  }
  have pays (i) : (k i).map (X i) = aid _ := by
    dsimp only [Slip.map, k, put]
    rw [Active.wl_passive, ← AF.map_seq, (v i).runit le_rfl,
      ← AF.map_seq, IsoA.inv_hom, AF.map_aid]
  refine ⟨k, hp.mono fun i e => ?_, ?_⟩
  · exact ⟨⟨le_rfl, e, rfl, fun _ h _ _ _ => h⟩, (sdiff_self ..).symm,
      Or.inr ⟨rfl, (M.bench i).F.map_isIso (v i).unit_iso⟩⟩
  · funext i j b
    rw [signed, Plate.signed, pays, Bench.Eye.map_aid, Mor.aid_push]

namespace Stream

variable {B : I → Tokens} (r : Stream M R B)

/-- Assemble flares from reels. -/
abbrev flare : Flare M R B where
  D y := (r y.1).D y.2
  E y := (r y.1).E y.2
  p y := (r y.1).p y.2

theorem scaled {U : UFrame I} {rate : I → ℝ}
    (h : ∀ᶠ t in R.U.f, (r t).Rated U rate) :
    r.flare.Scaled U rate :=
  (R.U.eventually_prod).mpr (h.mono fun _ e => e.1.and e.2)

theorem visible {P : Chromatic L R} {A : R.Year I → Tokens} {f : R.T → ℝ≥0∞}
    (hf : Tendsto f R.U.f (𝓝 0))
    (h : ∀ᶠ t in R.U.f,
      let a := fun i => A (t, i)
      let Z := fun i => a i ∪ B i
      ∀ k, Auth s Z k →
        (tag s m).score L ((r t).movie a (signed P t Z k)) = f t) :
    r.flare.Visible P s.U (s.unit m) A := by
  intro k e
  let movie := fun (t : R.T) =>
    let a := fun i => A (t,i)
    let Z := fun i => a i ∪ B i
    (r t).movie a (signed P t Z (fun i => k (t,i)))
  let cost := fun (y : R.Year I) => (movie y.1 y.2).cost / s.unit m y.2
  let N := fun y => ENNReal.ofReal (cost y)
  have step : ∀ᶠ t in R.U.f, Tendsto (fun i => N (t,i)) s.U.f (𝓝 (f t)) := by
    filter_upwards [h, R.U.eventually_prod.mp e] with t ht et
    rw [← ht (fun i => k (t,i)) et]
    exact (tag s m).tends (movie t)

  have hn : Tendsto N (R.frame s.U).f (𝓝 0) := by
    intro v hv
    exact (R.U.eventually_prod).mpr ((step.and (hf.eventually (eventually_eventually_nhds.mpr
      hv))).mono (fun _ e => e.1 e.2))
  have hn' := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp hn
  rw [ENNReal.toReal_zero] at hn'
  have hc : Tendsto cost (R.frame s.U).f (𝓝 0) :=
    hn'.congr (fun y => ENNReal.toReal_ofReal
      (div_nonneg (Movie.cost_nonneg _) ((tag s m).pos y.2).le))
  exact hc

end Stream

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
