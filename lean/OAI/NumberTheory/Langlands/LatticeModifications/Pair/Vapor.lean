module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.FuelAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ignited
public import OAI.NumberTheory.Langlands.ULPlan.Family

/-!
# Qualifying comparisons for the pairing reader

A throttle compares a station (grid) at the first speed to engines
at the faster systems.

* Requires much less than a specified natural line comparison.
* But does remember the repeated-box-line comparison on the seed
  across all spectators: a statement including external coefficients!

See also `Rise`: just the charge and price side of the comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG _root_.CategoryTheory Calibration _root_.Filter
open scoped Ac Topology

section

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable {D : TriCat.{0}} {P : Price D}

/-- Acceleration preserving HN data, to a bounded ultraprice. -/
structure FlightPlan (P : Price D) (K : BUP U C) (q : BUP.Prices C) where
  acc : AF D.ac K.cat.triCat.ac
  matchPrice : K.MatchesNow q
  display : P.Display (K.nowPrice q matchPrice.priced) acc.untri

/-- Pullback of limit. -/
def FlightPlan.read {K : BUP U C} {q : BUP.Prices C}
    (a : FlightPlan P K q) (χ : D → ℝ) (ψ : ∀ i, (C i).triCat → ℝ) : Prop :=
  ∀ Y (X : K.pre.Obj), Nonempty (a.acc.untri.obj Y ≅ K.ob X) →
    Tendsto (fun i => ψ i (X.val i)) U.f (𝓝 (χ Y))

/-- Just pricing: faster norms bounded by L. -/
def Rise (P : Price D) (χ : D → ℝ) (L : ℝ) : Prop :=
  ∃ (I : Type) (U : UFrame I) (_ : U.CI)
    (C : I → DGCat.{0}) (_ : ∀ i, Stable (C i))
    (K : BUP U C) (q : BUP.Prices C) (a : FlightPlan P K q)
    (ψ : ∀ i, (C i).triCat → ℝ), (∀ i, Bound (q i) (ψ i) L) ∧ a.read χ ψ

/-- `pair:stationdata` dyadic prices.
Allows moving shapes in a dilating compact. -/
def Climbs {ι : Type} {L : Lab ι} (P : L.Chart D)
    (m : ℕ) (χ : D → ℝ) : Prop :=
  ∃ S, IsCompact S ∧ ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, ∃ w ∈ S, (2^n : ℝ) • w ∈ L.tube ∧
      Rise (P.price ((2^n : ℝ) • w)) χ (B / (2^n)^m)

end

variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable {s : Format}

local notation "T" => U.ranked (fun _ => H)

variable {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
variable {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}

/-- Componentwise realization of wires passes to a map. -/
abbrev Device.Ready (d : ∀ i, Device H s (C i).triCat) (U : UFrame I) :=
  (U.ranked (fun _ => H)).PassFamily (devicePlan U d) (fun i => i)
    (fun i => (d i).engine.real)

/-- Wires in the faster coefficient ultraproduct. -/
abbrev fasterReal (h : Device.Ready d U) := (T).sendFamily _ _ _ h

/-- Acceleration equipped with a seed comparison.

`box`: the faster viewer, expressed as a gathering (`get`) on K,
reading the repeated box label.

`wire`: naturally in spectator Wb,
the realized explicit wire Xb agrees with the faster viewer on acc(Wb).
-/
structure Throttle (x : Station b s) (K : BUP U C)
    (d : ∀ i, Device H s (C i).triCat)
    extends FlightPlan x.price K (fun i => (d i).price) where
  box : K.Gather (devicePlan U d) (fun i => (d i).engine.box)
  ready : Device.Ready d U
  wire : AI ((tLeft x.box).seq (fasterReal ready)) (b.w.seq (acc.seq box.get))

namespace Throttle

variable (a : Throttle x K d)

abbrev viewer := a.acc.seq a.box.get

/-- Agreement even after identifying the accelerated seed
with a chosen representative. -/
abbrev identify (v : (T).cat) (X : K.pre.Obj)
    (g : IsoA (a.acc (b.w v)) (K.cat.triCat.pack (K.ob X))) :
    IsoA (fasterReal a.ready (x.box ⊗ₒ v)) (a.box.raw X) :=
  (a.wire.app v).trans (((a.box.get.iso g).trans (a.box.app X)))

section

variable (θ : ∀ i, (d i).engine.Theta (x.box.rep i))

abbrev left {v} (h : Accel.Admissible θ v) :
    Mor (Accel.src θ h) (fasterReal a.ready (x.box ⊗ₒ v)) :=
  (devicePlan U d).map _ _ fun i => (θ i).inWire (v.rep i)

abbrev right {v} (h : Accel.Admissible θ v) (bv : Accel.SeedBulk K d v) :
    Mor (Accel.src θ h) (a.box.raw (Accel.seedRep bv)) :=
  (devicePlan U d).map _ _ fun i => (θ i).inBox (v.rep i)

/-- On identifying the accelerated seed with the faster one, at
each spectator, θ gives the wire comparison. -/
def Realizes : Prop :=
  ∀ v, ∃ (h : Accel.Admissible θ v) (bv : Accel.SeedBulk K d v) (g : _),
    (a.left θ h).Epic ∧
    a.left θ h ≫ₐ (a.identify v (Accel.seedRep bv) g).hom = a.right θ h bv

end

/-- Test of kernel representation on an arrow out of the seed:
rank distance of the kernel from each explicit subobject of X⊗v. -/
def Distance (a : Throttle x K d) : Prop :=
  ∀ ⦃v y⦄ (f : Mor (b.w v) y) (L : Sb (x.box ⊗ₒ v)),
    (len _).sbDist ((x.seed.run s.box v).hom ≫ₐ (x.grid.eval s.box).map f).ker
        (x.real.sub L) =
      (len _).sbDist ((a.wire.app v).hom ≫ₐ a.viewer.map f).ker
        ((fasterReal a.ready).sub L)

/-- The pledge requirements on observation of the comparison. -/
structure Good : Prop where
  realizes : ∃ θ, a.Realizes θ
  agree {y z : b.cat.ac} (f : Mor y z) :
    (len _).rk ((x.grid.eval s.box).map f) = (len _).rk (a.viewer.map f)
  distance : Distance a

/-- Pulling an expensive direction pledge. -/
def Gets (V : ∀ i, Submodule ℝ ((C i).triCat → ℝ))
    (χ : b.cat → ℝ) (B : ℝ) : Prop :=
  ∃ ψ, (∀ i, ψ i ∈ V i ∧ Bound (d i).price (ψ i) B) ∧ a.read χ ψ

/-- Fast probe through this comparison, actual deformation version. -/
def Fast (χ : b.cat → ℝ) : Prop :=
  ∃ ψ, (∀ i, Ignited (d i).action (d i).price (ψ i)) ∧ a.read χ ψ

/-- With the small-change condition on deformations. -/
def FastPlus (χ : b.cat → ℝ) : Prop :=
  ∃ ψ, (∀ i, IgnitedPlus (d i).action (d i).price (ψ i)) ∧ a.read χ ψ

theorem FastPlus.broad {a : Throttle x K d} {χ} (h : a.FastPlus χ) : a.Fast χ := by
  obtain ⟨ψ, h, r⟩ := h
  exact ⟨ψ, fun i => (h i).broad, r⟩

end Throttle

/-- Warrant of acceleration for a charge at a station.

Any given `pair:system`-like throttle and comparison as in
`pair:cost` into authorized systems (certified by Wick).
-/
def Pledge (x : Station b s) (χ : b.cat → ℝ) (B : ℝ) : Prop :=
  ∃ (C : I → DGCat.{0}) (_ : ∀ i, Stable (C i))
    (K : BUP U C) (d : ∀ i, Device H s (C i).triCat)
    (V : ∀ i, Submodule ℝ ((C i).triCat → ℝ)) (a : Throttle x K d),
      (∀ i, Wick (d i) (V i)) ∧ a.Good ∧ a.Gets V χ B

theorem Pledge.rise [U.CI] {χ B} (h : Pledge x χ B) : Rise x.price χ B := by
  obtain ⟨C, _, K, d, _, a, _, _, ψ, t, r⟩ := h
  exact ⟨_, _, inferInstance, _, _, _, _, a.toFlightPlan, ψ, fun i => (t i).2, r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
