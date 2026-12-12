module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CellComparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalFrames
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Calibration

/-!
# Local comparison on a smooth affine base

A horizontal family satisfies the disk equations and the conjugation law.
The local comparison property relates these analytic conditions to coefficients
of the coordinatewise Katz operators in a de Rham frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin

open Filter _root_.Topology
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.IteratedPeriods FieldDifferentials
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.GenericFiber

variable {A : Type} [CommRing A] {ι : Type} [Fintype ι] {t : ι → A}
  {n : Type} [DecidableEq n] [Fintype n]

section CoordinatePatch
variable {K : Type} [CommRing K] [Algebra K ℂ] [Algebra K A]

/-- Neighborhoods, pointwise topology. -/
def nearPt (x : A →ₐ[K] ℂ) : Filter (A →ₐ[K] ℂ) :=
  Filter.comap (fun q : A →ₐ[K] ℂ => (q : A → ℂ)) (𝓝 (x : A → ℂ))

variable (K) in
/-- Open coordinate patch. -/
structure CoordinatePatch (t : ι → A) where
  s : Set (ι → ℂ)
  isOpen : IsOpen s
  pt : (ι → ℂ) → A →ₐ[K] ℂ
  hol (r : A) : AnalyticOnNhd ℂ (fun z => pt z r) s
  coord {z} : z ∈ s → pt z ∘ t = z
  openImage {z} : z ∈ s → ∀ᶠ q : A →ₐ[K] ℂ in nearPt (pt z), q ∘ t ∈ s ∧ pt (q ∘ t) = q

abbrev CoordinatePatch.p (c : CoordinatePatch K t) (z : c.s) : A →ₐ[K] ℂ := c.pt z

def CoordinatePatch.probe (c : CoordinatePatch K t) : C(c.s, (Sp A).pt ℂ) :=
  ⟨fun z => Sp.pt (c.p z).toRingHom,
    Sp.continuous_pt fun r => (c.hol r).continuousOn.domRestrict⟩

end CoordinatePatch

variable {K : Type} [Field K] [Algebra K ℂ] [Algebra K A]

/-- Good comparison family (horizontality and conjugation). -/
structure HorizontalFamily {T : Type} [TopologicalSpace T]
    (x : T → A →ₐ[K] ℂ) (X : T → HodgeSystem n) (ω : Matrix n n Ω[A⁄K]) : Prop where
  fits : IsHorizontalOnDisks x (fun z => (X z).P.val) ω
  conjugate (σ : Groups.GalC) (z w) :
    σ.toRingHom.comp (x z).toRingHom = (x w).toRingHom →
    ConjugateComparison CellComparison σ (X z) (X w).P

variable {Z Y : Cell (SchFT A)} {d : ℤ}

/-- Test for the displayed fiber in realized frames.

* `b` on Z gives the Betti basis at p.
* Pulling back the de Rham basis to Y along f gives exactly e at p,
  and f detects de Rham classes here.
-/
def Framed (f : Y ⟶ Z) (e : n → Y.HN d) (p : A →+* ℂ)
    (b : n → Z.HB (Sp.pt p) ℚ d) (X : HodgeSystem n) : Prop :=
  ∃ (x : Marked.Fiber Z p) (y : Marked.Fiber Y p)
    (r : x.cell.Frames (.id ℂ) d n),
    X = r.arch ⊤ ∧
    (∀ j, r.b j = x.π.pullB ℚ d (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl) (b j)) ∧
    Function.Injective (Cell.pullD d (y.map x f)) ∧
    ∀ j, Cell.pullD d (y.map x f) (r.d j) = y.evalN d (e j)

/-- Weak Betti stability hypothesis for Y (automatic for log pairs).
Over a contractible test, equality of two sections at a point propagates. -/
def Stable (Y : Cell (SchFT A)) (d : ℤ)
    {T : Type} [TopologicalSpace T] (p : C(T, (Sp A).pt ℂ)) : Prop :=
  ∀ {D : Type} [TopologicalSpace D] [ContractibleSpace D]
    (g : C(D, T)) (u v : D) (a b : Y.probeB (p.comp g) ℂ d),
    Y.evB ℂ d (p.comp g) u rfl a = Y.evB ℂ d (p.comp g) u rfl b →
    Y.evB ℂ d (p.comp g) v rfl a = Y.evB ℂ d (p.comp g) v rfl b

variable (K) in
def form (t : ι → A) (m : ι → Matrix n n A) : Matrix n n Ω[A⁄K] :=
  Matrix.of fun k j => ∑ i, m i k j • KaehlerDifferential.D K A (t i)

/-- Stability on logarithmic pairs and horizontality in local frames. -/
structure LocalComparison : Prop where
  stable {A : Type} [CommRing A]
      {T : Type} [TopologicalSpace T] (p : C(T, (Sp A).pt ℂ))
      (V : Cell (SNC A)) (d : ℤ) :
    Stable (Marked.LogRecipe.inside V) d p
  horizontal
      {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
      {ι : Type} [Fintype ι] {t : ι → A} {a : ι → Axis A}
      (ax : AxisCoordinates K A t a)
      (c : CoordinatePatch K t)
      {Z : Cell (SchFT A)} {d : ℤ}
      {J : Type} [SmallCategory J] {W : Cell J} {F : J ⥤ SchFT A}
      (smooth : ∀ j, Smooth (F.obj j).π)
      (stability : Stable (W.map F) d c.probe)
      (f : W.map F ⟶ Z)
      {n : Type} [DecidableEq n] [Fintype n]
      (e : n → (W.map F).HN d) (m : ι → Matrix n n A)
      (coeff : ∀ i j, (a i).op W F d (e j) = ∑ k, m i k j • e k)
      (b : n → Z.probeB c.probe ℚ d)
      (X : c.s → HodgeSystem n)
      (framed : ∀ z, Framed f e (c.p z).toRingHom
        (fun j => Z.evB ℚ d c.probe z rfl (b j)) (X z)) :
    HorizontalFamily c.p X (form K t m)

end OAI.NumberTheory.Transcendence.IteratedPeriods.GaussManin
