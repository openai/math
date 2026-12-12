module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CenteredArcs

/-!
# Safe arc bidisks

Uniform neighborhoods on which we can evaluate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Metric Filter _root_.Topology Set MarkedSystems

variable [Digit] {V : Chapel} {I : Type}

/-- Uniform stage for sheet and arc motions.
Both variables on open disks (arc disk punctured).
Room is clearance on *all* of S, even at limits. -/
structure Stage (V : Chapel) where
  S : Set V.T
  /-- CuspCoordinates constant. -/
  C : ℝ
  /-- Coefficient bound. -/
  B : ℝ
  /-- Sheet disk radius. -/
  size : ℝ
  /-- Arc disk radius. -/
  r : ℝ
  compact : IsCompact S
  pos : 0 < C
  bound : 0 < B
  size_pos : 0 < size
  good : 0 < r
  room (j : V.J) (w : ℂ) (hw : ‖w‖ < r) (t) (ht : t ∈ S)
    (z) (hz : z ∈ pen (V.f j).C.cusp C w) :
    ball z (min (‖w‖/2) size) ⊆ ((V.f j).P.U t : Set ℂ)

namespace Hour

variable (a : Hour V I)

/-- Valid parameters along the sheet motion. -/
structure Track {i : I} (p : a.Choice i) (g : V.T → V.A →+* ℂ)
    (D : Set V.T) (r : ℝ) : Prop where
  start : g (a.stop p).t = p.σ.comp a.b
  shown (j : V.J) : (V.f j).ShownOn D g ((a.stop p).fr j)
  lands (s : ℂ) (hs : ‖s‖ < r) : a.place p s ∈ D
  moves (s : ℂ) (hs : ‖s‖ < r) :
    Sheet.Moves V.sheet (g (a.stop p).t) (g (a.place p s)) s
  analytic (s : ℂ) (hs : ‖s‖ < r) (x) :
    AnalyticAt ℂ (fun z => g (a.place p z) x) s

structure AdmissibleStage (m : Stage V) : Prop where
  ar : a.Arithmetic
  bd : a.Bounded m.B
  zero {i : I} (p : a.Choice i) : a.place p 0 = (a.stop p).t
  lands {i : I} (p : a.Choice i) (s : ℂ) (hs : ‖s‖ < m.size) : a.place p s ∈ m.S
  cont {i : I} (p : a.Choice i) : ContinuousOn (a.place p) (ball 0 m.size)
  track {i : I} (p : a.Choice i) : ∃ g D, a.Track p g D m.size
  in_pen {i : I} (p : a.Choice i) (j : V.J)
      (w : ℂ) (hw : ‖w‖ < m.r) :
    a.arg p j w ∈ pen (V.f j).C.cusp m.C w

end Hour

theorem UnmarkedBlock.centered_on {A : Type} [CommRing A] {T : Type} [TopologicalSpace T]
    (F : UnmarkedBlock A T) {S : Set T} (hs : IsCompact S) : F.P.Centered S F.C.cusp := by
  refine MarkedLines.centered_of hs F.hole F.cont (fun d => ?_) F.puncturedLine
  by_cases h : d.1 = 0
  · exact .inl ⟨show 0 ∈ F.C.holes from h ▸ d.2, fun t _ => (F.centered d t).mpr h⟩
  · exact .inr (fun t _ => (F.centered d t).not.mpr h)

namespace Hour.AdmissibleStage

variable {a : Hour V I} {i : I} {m : Stage V}

theorem clearance (ha : a.AdmissibleStage m) (p : a.Choice i) (j : V.J)
    (s w : ℂ) (hs : ‖s‖ < m.size) (hw : ‖w‖ < m.r) :
    ball (a.arg p j w) (min (‖w‖/2) m.size) ⊆ ((V.f j).P.U (a.place p s) : Set ℂ) :=
  m.room _ w hw _ (ha.lands _ s hs) _ (ha.in_pen p _ w hw)

theorem exists_at (ha : a.AdmissibleStage m) (p : a.Choice i) (j : V.J)
    (s w : ℂ) (hs : ‖s‖ < m.size) (hw : ‖w‖ < m.r) (hw₀ : w ≠ 0) :
    ∃ y, a.At p j s w y :=
  (V.f j).P.exists_over (ha.clearance p j s w hs hw (mem_ball_self (lt_min (by positivity) m.size_pos)))

theorem gathered (ha : a.AdmissibleStage m) : a.Gathered m.S :=
  fun _ p => (ha.zero p) ▸ ha.lands p 0 (by simpa using m.size_pos)

end Hour.AdmissibleStage

theorem Hour.one_of_straight (a : Hour V I) (h : ∀ j, a.u j = Polynomial.X) :
    a.Bounded 1 := by
  intro i p j m
  rw [h, Polynomial.coeff_X]
  split <;> simp

-- Existence in StageProof.

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Filter

def HaveStages : Prop :=
  ∀ [Digit] {V : Chapel} {I ι : Type} {L : Filter ι} {a : ι → Hour V I},
    HodgeSpread L a ∨ HeightSpread L a →
      ∃ m : Stage V, ∀ᶠ n in L, (a n).AdmissibleStage m

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
