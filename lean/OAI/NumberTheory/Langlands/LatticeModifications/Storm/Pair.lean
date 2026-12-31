module
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Insurance
public import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Prism
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Delight
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Vesper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cellar.Eve
import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Channel
import OAI.NumberTheory.Langlands.LatticeModifications.Storm.Expansion

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
set_option autoImplicit false
open ArithmeticIntersections Arith LatticeModifications Supply Emission ArithmeticShtukas Gig Choreo Stereo _root_.Filter Twilight Dawnfold
open Cabaret Cellar

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {W : Palace S} {D : Daylight S} {c : Counter W} {Y : WireSys W.bg.N}
    {v : View S c.seat.sys Y} {x y : Col → S.clock.Color}
    {r s : Rider c v.style.a} {ir : Slip Y r.out} {is_ : Slip Y s.out}

abbrev bends (v : View S c.seat.sys Y) (r : Rider c v.style.a)
    (ir : Slip Y r.out) (y : Col → S.clock.Color) : Bend r Y where
  copy := v.style.near r.l y
  lag := v.style.mist r.l y
  path I := ((r.rower ir).pool v.style y I).far

-- This Bend is Open: near/far weather and the replay geometry we need.
lemma opens (agree : ∀ z ∈ c.face, y z = x z) (sky : v.style.Sky r.l c.face y) :
    (bends v r ir y).Open (v.style.near r.l x) where
  mirror := ⟨rfl, agree, fun _ _ => rfl⟩
  fits := sky.near
  near _ _ _ := {
    shades := rfl
    fit := sky.near
    climate := sky.near.legal.climate (.of_forall fun _ => rfl)
    fits := .of_forall fun _ => sky.near
    colors := fun _ => rfl
    side := fun _ => rfl
    tag := fun _ _ _ => rfl }
  far I U := {
    shades := rfl
    fit := sky.mist
    climate := by
      let run := (bends v r ir y).path I
      have t : Tendsto (fun i : run.Log => (i.2 : ℤ)) (run.during U).f Night.f :=
        fun _ h => U.eventually_bind.mpr (.of_forall fun _ => h)
      exact sky.climate.pullFamily t
    fits := .of_forall fun i => sky.lag i.2
    colors := fun _ => rfl
    side := fun _ => rfl
    tag := fun _ _ _ => rfl }

abbrev pins (c : Counter W) (k : ℕ) : Pins := ⟨(c.pair.x, k), (c.pair.y, k), c.j⟩

variable [VelocityKit.{0}] [Serre.Available.{0}]

-- Get Coupled and ReadsTatted for the two new near meetings according
-- to `Channel`. `parterre` is exactly the new near meeting:
-- the new pins have exactly the right slots, regardless of choice of k.
lemma channel (eve : DuetEvening D W.good)
    [Y.Attained] [Y.Independent] {f : Face} {k : ℕ}
    (rep : v.Repeats) (nr : v.style.Ready r.l) (ns : v.style.Ready s.l)
    (cr : r.n = nr.cradle) (cs : s.n = ns.cradle)
    (see : ∃ L, v.Sees (r.rower ir) f y L ∧ v.Sees (s.rower is_) f y L)
    (sub : c.face ⊆ f) (concert : InConcert f y (pins c k) c.w) :
    Channel D (bends v r ir y) (bends v s is_ y) := by
  rintro I U E K wide run h ⟨μ, near, far⟩ ⟨μ', near', far'⟩
  rw [cr] at near far
  rw [cs] at near' far'
  obtain ⟨-, -, coupled, read, read'⟩ :=
    eve v (r.rower ir) (s.rower is_) f y (pins c k) r.n.ref s.n.ref c.w nr ns K E wide μ μ'
      rep (W.good_o r.p r.e r.strong r.l) (W.good_o s.p s.e s.strong s.l)
      see (h.trans sub) concert run near far near' far'
  exact ⟨read, read', coupled⟩

/-- Issuance through Eve on an expanded palette. -/
public theorem issuance [Reamp.{0}] [Vesper] (pr : Prism W.shop)
    (g : Delight W D) (eve : DuetEvening D W.good) : Insurance W D := by
  constructor
  intro c Y att ind v x r s ir is_ nr ns rep see short short' cr cs hr hs
  obtain ⟨f, y, k, q, sub, agree, sr, ss, left, right, eq, pos, vel⟩ :=
    expansion r.l short hr.sky.velocity.1.native s.l short' hs.sky.velocity.1.native
      c.pair.x c.pair.y
  have concert : InConcert f y (pins c k) c.w := by
    have p : 0 < (q : ℝ) := by exact_mod_cast pos
    rintro z (rfl|rfl)
    · exact ⟨left, q, p, vel⟩
    · rw [eq] at vel
      exact ⟨right, q, p, vel⟩
  have wire : Channel D (bends v r ir y) (bends v s is_ y) :=
    channel eve rep nr ns cr cs (see f y sr ss) sub concert
  exact complete pr g hr hs
    (opens agree (Vesper.sky nr fun _ h => sr.clear _ (sub h)))
    (opens agree (Vesper.sky ns fun _ h => ss.clear _ (sub h))) wire

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
