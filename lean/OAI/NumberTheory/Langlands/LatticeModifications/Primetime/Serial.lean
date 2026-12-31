module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Actors
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Dawn

/-!
# Primetime on the Rush finale

A serial (q = film), launched through frame V with per-phase
appointment terrain T and temperature W, at host F, and selecting
reruns J, gives a final pad. All sampled records and the calendar
literally line up to that pad and those years.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Cuisine Sleeve Emission Filter
open scoped Ac

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
    {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
    {K : Ac.{0}} [Tensor K] {S : Script} {q : Rush.Film l K S}

structure Serial (q : Rush.Film l K S) (y : ℕ → g.QuakeShape) where
  I : Type
  V : UFrame I
  T : I → Terrain l y
  W : I → ℝ
  F : Face
  J : I → UFrame ℕ

namespace Serial
variable (s : Serial q y)

abbrev Row := Σ _ : s.I, ℕ
abbrev frame := s.V.bind s.J
abbrev terrains (j : s.Row) := s.T j.1
abbrev temps (j : s.Row) := s.W j.1

abbrev stage := Rush.stage s.frame

abbrev m := (q.finalPoint s.frame s.F s.terrains).data
abbrev years := q.years (s.temps ∘ (Sigma.fst : Rush.StageIdx s.Row → s.Row))
abbrev M := s.years.machine s.m
abbrev v := s.years.viewer s.m
abbrev station := s.m.station s.stage

abbrev ground (e) := (q.canon s.F (s.T e)).data
abbrev yearsAt (e) := q.years (fun _ : Rush.Index => s.W e)
abbrev MAt (e) := (s.yearsAt e).machine (s.ground e)
abbrev vAt (e) := (s.yearsAt e).viewer (s.ground e)
abbrev stationAt (e) := (s.ground e).station Rush.frame

def calendar : Calendar where
  E := s.I
  T _ := Rush.Index
  V := s.V
  J := s.J
  W _ := Rush.frame
  M := s.MAt
  v := s.vAt

def track (F : Face) : s.calendar.Track where
  F := F
  batch := 5
  K e := (s.ground e).kit
  s e := (s.ground e).scale
  starts e i := ((s.ground e).kit i).Struck F 3

theorem station_track (F : Face) : s.station F = (s.track F).era := rfl
theorem machine_eq : s.calendar.machine = s.M := rfl
theorem viewer_eq : s.calendar.viewer = s.v := rfl

end Serial

variable {t : Stereo.Twin} {Z : Type}

/-- The cuts of a pair of horizontal torches indexed by temperature.
(The punch isn't needed at this step.) -/
abbrev Spotlight (q : Rush.Film l K S) :=
  Bool → (w : ℝ) → (m : S.Record) → ℚ → Bool → (A : Tokens) →
    (q.year w).lamp.Cut (((q.year w).gear m).v (deg A))

namespace Spotlight
variable {I : Type} (k : Spotlight q)

def booth (W : I → ℝ) (m : (S.theme I).Records) :
    Booth ((q.years W).viewer m) :=
  fun a b c i => k a (W i) (m i) b c

variable [Serre.Available.{0}]

abbrev Shoots (z : Zoom t Z) (F : Face) (U : UFrame I) (T : I → Terrain l y) (W : I → ℝ) :=
  let m := (q.finalPoint U F T).data
  let w := W ∘ (Sigma.fst : Rush.StageIdx I → I)
  Casts (m.station (Rush.stage U) t.face) ((q.years w).viewer m) (k.booth w m) z

end Spotlight

namespace Serial
variable (s : Serial q y) (z : Zoom t Z)

-- binder name (p is floor prime)
variable (k : Spotlight q)

abbrev spots : Booth s.v :=
  k.booth _ s.m

abbrev summer : Summer s.calendar :=
  fun e => k.booth _ (s.ground e)

variable [Serre.Available.{0}]

abbrev Evening : Prop :=
  k.Shoots z s.F s.frame s.terrains s.temps

abbrev Matinee (e : s.I) : Prop :=
  ∀ a, InTown (z.promoter (s.stationAt e t.face) (s.summer k e) a) (s.J e)

abbrev lineup (r : Recipe s.stage s.v.lamp Z) :
    Program (s.station t.face) s.v Z :=
  z.program (s.station t.face) (s.spots k) r

abbrev previewPlan (e) (r : ℕ → Recipe Rush.frame (s.vAt e).lamp Z) :
    Sleeve.Plan (s.stationAt e t.face) (s.vAt e) Z :=
  z.plan (s.stationAt e t.face) (s.summer k e) r

variable [GeneralizedBooleanAlgebra Z]

structure Shows (r : Recipe s.stage s.v.lamp Z) (u : Reruns s.calendar Z) : Prop where
  strait : z.σ.Sound
  aperture (a : Bool) : 0 < z.aperture a
  shared : Shared (s.track t.face) z.σ.Wide r u
  evening : s.Evening z k
  matinee : ∀ᶠ e in s.V.f, s.Matinee z k e
  preview : ∀ᶠ e in s.V.f, Preview (s.previewPlan z k e (u e)) (s.J e)

variable [OpenWater] {s z k}
    {r : Recipe s.stage s.v.lamp Z} {u : Reruns s.calendar Z}

theorem Shows.season (h : s.Shows z k r u) :
    Season (s.track t.face) z (s.summer k) r u where
  sound := h.strait
  pos := h.aperture
  face := rfl
  facilities := h.evening.facilities
  filmed := h.evening.side
  shared := h.shared
  preview := h.preview
  coarse a := h.matinee.mono (fun _ play => play a)

theorem Shows.air [AirAPI] [s.stage.CI] (h : s.Shows z k r u) :
    (s.lineup z k r).OnAir := by
  let : s.calendar.U.CI := ‹s.stage.CI›
  exact h.season.air

end Serial

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
