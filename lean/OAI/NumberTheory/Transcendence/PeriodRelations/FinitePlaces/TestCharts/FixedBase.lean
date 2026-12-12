module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.WalkBasis
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoPanel
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Contours

/-!
# Mounting premeasurements on fixed base

An indexing convenience: we want several old setups, sharing
literally one base (not necessarily the geometric projective base
scheme; rather the punctured line and anchor).

We also formulate the geometric data needed on a Door:
`Seal`, a compactification of the family
and a premeasurement stage for the family compact-support cohomology.
Context S6, see Slide and the plan referenced there; here we freely
reuse the premeasurement setup of old P1 (`MumfordTate.M`), in particular
its cubical framework.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts

open MumfordTate MumfordTate.M AlgebraicGeometry

namespace Mounting

/-- The family with identified polynomial. -/
structure Scene (B : L.Base) where
  n : ℕ
  ι : Type
  [fintype : Fintype ι]
  line : NcfLine (Cube (Fin n)) ι ℚ
  eqn : line.d = B.line.d

attribute [instance] Scene.fintype

variable {B : L.Base}

abbrev Scene.chart (W : Scene B) : MeasuringChart W.line.s W.line.D where
  inc := W.line.aff.inc
  d := B.line.d
  over := W.line.aff.over
  openImm := W.line.aff.openImm
  divisor := by rw [← W.eqn]; exact W.line.aff.divisor
  coeff_zero := by rw [← W.eqn]; exact W.line.aff.coeff_zero
  coeff_one := by rw [← W.eqn]; exact W.line.aff.coeff_one
  sep := B.sep
  leading := by rw [← W.eqn]; exact W.line.aff.leading

abbrev Scene.family (W : Scene B) : NcfLine (Cube (Fin W.n)) W.ι ℚ :=
  { W.line with aff := W.chart }

lemma Scene.anchor (W : Scene B) : W.family.Anchors B.a :=
  ⟨B.shape, B.card, B.pos, B.small, B.clear⟩

/-- Stage with fixed base and degree. -/
structure Step (B : L.Base) (r : ℕ) where
  scene : Scene B
  beacon : scene.family.Beacon r

abbrev Step.stage {r} (W : Step B r) : Stage where
  n := W.scene.n
  ι := W.scene.ι
  C := W.scene.family
  r := r
  beacon := W.beacon
  a := B.a
  anchor := W.scene.anchor

end Mounting

open Mounting Module

/-- A setup on the given base, in the given degree. -/
structure Mount (B : L.Base) (r : ℕ) where
  step : Step B r
  u : ℕ
  f : ℕ
  t : ℕ
  P : M.Probe B (Fin u) (Fin f) (Fin t)
  b : Basis (Fin u ⊕ Fin f ⊕ Fin t) ℚ (step.stage.hereB ℚ)

namespace Mount

variable {B : L.Base} {r : ℕ}

/-- Underlying setup. -/
abbrev obj (W : Mount B r) : Setup :=
  ⟨W.step.stage, W.u, W.f, W.t, W.P, W.b⟩

/-- Mount a setup. -/
abbrev of (S : Setup) : Mount S.base S.r :=
  ⟨⟨⟨S.n, S.ι, S.C, rfl⟩, S.beacon⟩, S.u, S.f, S.t, S.P, S.b⟩

lemma of_obj (W : Mount B r) : (of W.obj : Mount B r) = W := by
  obtain ⟨⟨@⟨n, ι, f, line, e⟩, _⟩, _⟩ := W
  obtain ⟨⟨d, _⟩, _⟩ := B
  change _ = d at e
  subst d
  rfl

end Mount

open CategoryTheory Polynomial

/-- t is measuring variable (origin ordinary-probe cusp).
s is Door variable (0,p are special-probe cusps). -/
def sVal (c : ℕ) {A : Type*} [CommRing A] (t : A) : A :=
  1 + c * t

lemma map_sVal {A D : Type*} [CommRing A] [CommRing D] (f : A →+* D) (c : ℕ) (t : A) :
    f (sVal c t) = sVal c (f t) := by
  simp [sVal]

/-- Special cusps in measuring coordinate. -/
def stop (p c : ℕ) (i : Bool) : ℚ :=
  ((endpt p i : ℚ) - 1) / c

lemma sVal_stop (p : ℕ) {c : ℕ} (hc : c ≠ 0) (i : Bool) :
    sVal c (stop p c i) = endpt p i := by
  rw [sVal, stop, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hc), add_sub_cancel]

variable {p : ℕ} [Fact p.Prime]

/-- s to t over ℚ. -/
def stretch (p : ℕ) [Fact p.Prime] (c : ℕ) : (LocalInt p)[X] →+* ℚ[X] :=
  eval₂RingHom (C.comp (algebraMap _ ℚ)) (sVal c X)

lemma stretch_X (c : ℕ) : stretch p c X = sVal c X := by
  simp [stretch]

lemma stretch_C (c : ℕ) (a : LocalInt p) :
    stretch p c (C a) = C (algebraMap (LocalInt p) ℚ a) := by
  simp [stretch]

abbrev generic (p : ℕ) [Fact p.Prime] :=
  Sp.map (algebraMap (LocalInt p) ℚ)

lemma eval_stretch {c : ℕ} (hc : c ≠ 0) (i : Bool) :
    Sp.map (evalRingHom (stop p c i)) ≫ Sp.map (stretch p c) =
      generic p ≫ endInc p i := by
  rw [generic, endInc, ← Sp.map_comp, ← Sp.map_comp]
  congr 1
  refine Polynomial.ringHom_ext ?_ ?_
  · intro
    simp only [RingHom.comp_apply, stretch_C, coe_evalRingHom, eval_C]
  · simp only [RingHom.comp_apply, stretch_X, map_sVal, coe_evalRingHom, eval_X,
      sVal_stop p hc i, map_natCast]

variable {T : QTest p} {L : Slide T}

/-- V viewed as family over t-line. -/
abbrev Door.family (D : Door L) (c : ℕ) : SchFT ℚ[X] :=
  D.V.baseChange (Sp.map (stretch p c))

/-- A compactification and cubulation of Y on a stage.
The panel of the cube marks boundary only up to the vertical fibers:
the whole boundary D can be larger. -/
structure Compacting (S : Stage) (Y : SchFT ℚ[X]) where
  cartesian : Cube.IsCartesian S.C.affine
  axes (i) : IsClosedImmersion (S.C.affine.map (Cube.stop (Cube.one i))).hom
  panel : Cube.Panel S.C.affine
  j : Y ⟶ S.C.affine.obj Cube.empty
  D : SchFT ℚ[X]
  boundary : D ⟶ S.C.affine.obj Cube.empty
  pair : SFT.TruePair boundary j
  inc : panel.D ⟶ D
  inc_boundary : inc ≫ boundary = panel.j
  ordinary : ∀ x ∈ Set.range boundary.hom,
    S.C.d ∉ ((S.C.affine.obj Cube.empty).π x).asIdeal → x ∈ Set.range panel.j.hom

instance {S : Stage} {Y : SchFT ℚ[X]} (J : Compacting S Y) :
    IsOpenImmersion J.j.hom := J.pair.openImm

instance {S : Stage} {Y : SchFT ℚ[X]} (J : Compacting S Y) :
    IsClosedImmersion J.boundary.hom := J.pair.closed

/-- Door mounted with a compactification.
All on the base B, with scaling c and cusps as indicated. -/
structure Seal (D : Door L) (B : MumfordTate.L.Base) where
  c : ℕ
  nz : c ≠ 0
  poles (i : Bool) : B.line.d.eval (stop p c i) = 0
  at_prime : ‖sVal c (B.a : ℚ_[p])‖ ≤ (p : ℝ)⁻¹
  xM : Mount B (T.d + 1)
  based : xM.obj.Based xM.obj.b
  compact : Compacting xM.obj.toStage (D.family c)

namespace Seal
variable {D : Door L} {B : MumfordTate.L.Base}

/-- Setup for the compactification (we only require it based). -/
abbrev M (A : Seal D B) := A.xM.obj

end Seal

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts
