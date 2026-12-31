module
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.Junction
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.VocalScore
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainMail
public import OAI.NumberTheory.Langlands.GenericCylinder

/-!
# Arithmetic missions

ABI for realizations into generic fibres of actual donors.

* `Backdrop`: global wire data in the **physical** orientation.
* `Outpost`: specialization on neutral wires to a local generic fibre;
  `sys` is the actual horizontal system.
* `Mission`: a station year tests a solution at actual terrains,
  potentially after a lag. The arithmetic specialization of
  a candidate cut is a junction, i.e., preserves all PP operations in
  that lag.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac

structure Backdrop where
  N : Ac.{0}
  [tensor : Tensor N]
  K : LabelKit
  rates : RateAtlas K
  gears : Gears
  rep : KitRep K N

attribute [instance] Backdrop.tensor

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

namespace Backdrop

variable (B) (S)

abbrev Addr (w : Sigils) := address S B.rates w

abbrev wire (w : Sigils) := B.rep.wire (B.Addr S w)

abbrev Cuts (W : WireSys B.N) (w : Sigils) := W.pred (B.wire S w)

end Backdrop


open EN
variable [GenericKit.{0}]

structure Outpost (B : Backdrop) where
  p : Nat.Primes
  C : Ac.{0}
  [abel : Abel C]
  [tau : TauDepth C]
  [meas : Measured C]
  [comp : LengthComplete C]
  [localCore : LocalCore C]
  [sem : SemTensor C]
  [tail : TailTensor C]
  [scalar : Subsingleton (Eval C)]
  cast : TFun B.N (FB C)
  tuner : Tuner
  geo : Geo B.K
  choir : Choir B.rates geo p
  vocal : Vocal (B.rep.seq cast.core) geo

attribute [instance] Outpost.abel Outpost.tau Outpost.meas Outpost.comp Outpost.localCore
  Outpost.sem Outpost.tail Outpost.scalar

namespace Outpost

variable (o : Outpost B)

abbrev rep : KitRep B.K (FB o.C) := B.rep.seq o.cast.core

abbrev fiber : TFun B.N (FG o.C) := o.cast.seq (genT o.C)

abbrev sys : WireSys B.N := o.fiber.wireSys

abbrev vox [VelocityKit.{0}] := o.vocal.vox o.choir o.tuner

abbrev bundle (S : FieldSetup F) (w : Sigils) : FB o.C :=
  o.cast (B.wire S w)

/-- On a word, the actual cuts: also definitionally `B.Cuts S o.sys w`. -/
abbrev Cuts (S : FieldSetup F) (w : Sigils) :=
  Sb (gen o.C (o.bundle S w))

end Outpost

structure Mission (W : WireSys B.N) (o : Outpost B)
    (l : S.Scope o.p) (y : ℕ → S.QuakeShape) where
  I : Type
  U : UFrame I
  terrain : I → Terrain l y
  crossing : W.Junction (fun _ : I => o.sys)


namespace Mission

open Filter _root_.Topology

variable {W : WireSys B.N} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

variable (m : Mission W o l y)

abbrev Valid := m.crossing.Valid m.U

abbrev Shadow {w : Sigils} (x : B.Cuts S W w) (z : m.I → o.Cuts S w) : Prop :=
  m.crossing.rel x z

abbrev lift {w : Sigils} (x : B.Cuts S W w) : m.I → o.Cuts S w :=
  m.crossing.lift x

variable {I : Type} {T : I → WireSys B.N}

abbrev Run (T : I → WireSys B.N) (o : Outpost B) (l : S.Scope o.p) (y : ℕ → S.QuakeShape) :=
  ∀ i, Mission (T i) o l y

namespace Run

variable (r : Run T o l y)

abbrev Log := Σ i, (r i).I
abbrev during (U : UFrame I) : UFrame r.Log := U.bind fun i => (r i).U
abbrev down (U : UFrame I) : (r.during U).Reindex U := U.bindFst _

abbrev site (j : r.Log) := (r j.1).terrain j.2

def Works (U : UFrame I) : Prop := ∀ᶠ i in U.f, (r i).Valid

abbrev Actual (w : I → Sigils) := ∀ j : r.Log, o.Cuts S (w j.1)

def Takes (U : UFrame I) {w : I → Sigils}
    (x : ∀ i, B.Cuts S (T i) (w i)) (z : r.Actual w) : Prop :=
  ∀ᶠ i in U.f, (r i).Shadow (x i) (fun j => z ⟨i,j⟩)


variable {U : UFrame I} {w : I → Sigils}

def lifted (x : ∀ i, B.Cuts S (T i) (w i)) : r.Actual w :=
  fun j => (r j.1).lift (x _) j.2

variable {r} {x x' : ∀ i, B.Cuts S (T i) (w i)} {z z' : r.Actual w}

lemma Works.takes (h : r.Works U) (x : ∀ i, B.Cuts S (T i) (w i)) :
    r.Takes U x (r.lifted x) :=
  h.mono fun _ hi => hi.lift_rel _

lemma Works.inf (h : r.Works U) (hx : r.Takes U x z) (hy : r.Takes U x' z') :
    r.Takes U (fun i => x i ⊓ x' i) (fun j => z j ⊓ z' j) := by
  filter_upwards [hx,hy,h] with _ x y h using h.inf x y

lemma Works.gap (h : r.Works U) (hx : r.Takes U x z) (hy : r.Takes U x' z')
    {a : I → ℝ} (ha : ∀ i, 0 < a i) :
    ∀ᶠ j in (r.during U).f, |gap (z j) (z' j) - gap (x j.1) (x' j.1)| < a j.1 := by
  apply U.eventually_bind.mpr
  filter_upwards [hx,hy,h] with i x y h
  simpa only [Metric.mem_ball, Real.dist_eq] using
    (h.tendsto_gap x y).eventually (Metric.ball_mem_nhds _ (ha i))


lemma Works.rank (h : r.Works U) (hx : r.Takes U x z)
    {a : I → ℝ} (ha : ∀ i, 0 < a i) :
    ∀ᶠ j in (r.during U).f, |rk (z j) - rk (x j.1)| < a j.1 := by
  apply U.eventually_bind.mpr
  filter_upwards [hx,h] with i x h
  simpa only [Metric.mem_ball, Real.dist_eq] using
    (h.rank x).eventually (Metric.ball_mem_nhds _ (ha i))

end Run

end Mission
end OAI.NumberTheory.Langlands.LatticeModifications

