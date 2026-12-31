module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Era
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexDefs
public import OAI.NumberTheory.Langlands.UFrame.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule

/-!
# Upper estimate ABI

The environment is a Surface. The local pressure theorem will specialize
this to the Surface of a station's SaleBook, using a valid Capsule.

Zero setups: `Z` can be empty; the joint shell has no constraints then.
`cost`-gap without baseline does not require rank of bottom zero, but we
intend use with zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open FieldSetup MGL Filter

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I}

namespace Stand

variable (r : Station I l y) (A : Badges) (v : Viewport U) (B : Stand r.v Z)

def sky (z : S.Pegboard Z → ℝ) : Set (U.Sky (r.poses A)) :=
  U.sees (B.jobs r A v.width z)

lemma sky_anti : Antitone (B.sky r A v) :=
  fun _ _ h => U.sees_mono (B.jobs_anti r A (fun i => (v.width_pos i).le) h)

lemma sky_open (z) : IsOpen (B.sky r A v z) := (U.isClopen_sees _).isOpen


variable {X : Type*} [Lattice X] [Ranked X] [Lowers X] [OrderBot X]
  (P : Surface (U.Sky (r.poses A)) X)

/-- The local box envelope (`P` at height `h`), at a relative depth. -/
def ask (z) (h : ℝ) := P.env (B.sky r A v z) (fun _ => h)

/-- Richness and upper bounds in the positive closure.
Caller supplies an aperture; `Upper` doesn't imply its existence
without knowledge of cone geometry. -/
structure Upper : Prop where
  rich {z} : z ∈ Crystal.wing B.cone → P.Rich (B.sky r A v z)
  gate (x) : Crystal.Gate (Crystal.wing B.cone) fun z h => B.ask r A v P z h ≤ x
  cost {z} (hz : z ∈ Crystal.wing B.cone) (h : ℝ) (s : ℝ) (hs : 0 ≤ s) :
    gap (B.ask r A v P z h) (B.ask r A v P z (h - s)) ≤
      s * (r.s0.sigma A * B.area * simplexVol z h)

variable {r A v B P}

lemma Upper.forms (u : B.Upper r A v P) {z} (hz : z ∈ Crystal.wing B.cone) (h : ℝ) :
    P.Forms (B.ask r A v P z h) (B.sky r A v z) (fun _ => h) :=
  (u.rich hz).forms (.const (B.sky_open r A v z) h)

lemma ask_nonpos (z) {h : ℝ} (hh : h ≤ 0) : B.ask r A v P z h = ⊥ :=
  P.env_free fun _ _ => hh

end Stand

namespace Era

variable (r : Station I l y) (A : Badges) (v : Viewport U) (E : Era r.v Z J)

/-- Market region at one stand, a `U`-clopen pose set.
The scale fraction `t` is introduced here so that era orders
at `z` can use stand calls at all `t>0`. -/
def pole (z : S.Pegboard Z → ℝ) (t : ℝ) (j : J) (c : (E.batch j).ι) :=
  ((E.batch j).stand c).sky r A v ((E.R j * t) • z)

lemma pole_open (z t j c) : IsOpen (E.pole r A v z t j c) :=
  Stand.sky_open ..

variable {X : Type*} [Lattice X] [Ranked X] [Lowers X] [OrderBot X]
  (P : Surface (U.Sky (r.poses A)) X)

def rectangle (z : S.Pegboard Z → ℝ) (j : J) (c : (E.batch j).ι) (t h : ℝ) :=
  P.env (E.pole r A v z t j c) (fun _ => h)

lemma rectangle_eq_ask (z j c t h) :
    E.rectangle r A v P z j c t h =
    ((E.batch j).stand c).ask r A v P ((E.R j * t) • z) h :=
  rfl

end Era

end OAI.NumberTheory.Langlands.LatticeModifications
