module

public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.FramesAPI
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.MeterEngine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire

/-!
# Frames on engines

Links arithmetic height vectors to operator symbols, via horizontal families
with generic frames.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine

open ED Forms ArithmeticIntersections
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {R : Arith} (e : W.Engine R)

/-- Reference bundle on a wire. -/
abbrev bundle (X : W.C) : R.Bundle := (e.form X).rep

/-- Pairwise compatibility with tensor. -/
def Tensorial : Prop :=
  ∀ X Y, ∃ i : IsoA (e.gen X ⊗ₒ e.gen Y) (e.gen (X ⊗ₒ Y)),
    ((e.form X).tensor (e.form Y)).reframe i = e.form (X ⊗ₒ Y) ∧
    ∀ (f : Mor X X) (g : Mor Y Y),
      (e.gen.map f ⊗ₐ e.gen.map g) ≫ₐ i.hom = i.hom ≫ₐ e.gen.map (f ⊗ₐ g)

variable [Algebra K0 k] (s : Scalar R)

def Over : Prop :=
  ∀ a, R.kEnd (e.scalar (algebraMap K0 k a)) = s a

variable [Division] [KAction W.scalar]

/-- Framed reading: a family on the arithmetic side and rational operator
representation on a wire, compatible via a based gauge.
-/
structure Read {d : Type} [Fintype d] {X : W.C} {B : CommAlgCat.{0} k}
    (D : Diagram d R.B) (p : Framed k d B) (ρ : B →ₐ[k] W.End X) : Prop where
  horizontal : s.Horizontal D
  rat : (W.meter X).Rational ρ
  pos : 0 < W.size X
  presents : Presents D (e.bundle X) p fun x => e.gen.map (KEnd.hom (ρ x))

/-- Arithmetic vector witnessed on a wire. -/
def Visible (v : s.H) : Prop :=
  ∃ (d : Type) (_ : Fintype d) (D : Diagram d R.B) (X : W.C) (B : CommAlgCat.{0} k)
    (p : Framed k d B) (ρ : B →ₐ[k] W.End X) (x : d → GaussRat),
    e.Read s D p ρ ∧ v = s.vec D (GaussRat.toComplex ∘ x)

/-- Height visible subspace. -/
def visible : Submodule ℂ s.H :=
  (Submodule.span ℂ {v | e.Visible s v}).topologicalClosure

lemma visible_mem {v : s.H} (h : e.Visible s v) : v ∈ e.visible s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span h)

variable [Points k] [Points.FramesAPI k]

/-- Exact unary calibration. -/
def Calibrated : Prop :=
  ∀ {d} [Fintype d] {X B D p} {ρ : (B : CommAlgCat k) →ₐ[k] W.End X},
    e.Read s D p ρ → ∀ x : d → GaussRat,
      (W.meter X).q ρ (p.phi x) = (gram D (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine
