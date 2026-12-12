module

public import OAI.NumberTheory.Transcendence.Geo.Log.Uniform
public import OAI.NumberTheory.Transcendence.Geo.Log.PolyForm
public import OAI.NumberTheory.Transcendence.Geo.Ncf.Log
public import OAI.NumberTheory.Transcendence.Geo.Katz.HConn

/-!
# Gauss-Manin facts for diagrams of normal crossings families
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LogFam OAI.NumberTheory.Transcendence.LogSch

namespace OAI.NumberTheory.Transcendence

namespace NcfFacts

variable {J : Type} [SmallCategory J]

/-- Conclusions for an arbitrary noetherian ring of coefficients. -/
structure Basic {R : Type} [CommRing R] {d : R[X]}
    (F : J ⥤ LogFam (polyLine d)) : Prop where
  solid : Solid F
  transverse : Transverse F (polyProjection d) (polyForm d)

/-- Conclusions for a coefficient field embedded into ℂ. -/
structure Regular {k : Type} [Field k] [Algebra k ℂ] {d : k[X]}
    (F : J ⥤ LogFam (polyLine d)) : Prop where
  uniform (W : Cell J) : Uniform F (𝟙 (Sp k[X])) W
  residue (W : Cell J) (i : ℤ) {I : Type} [Fintype I] [DecidableEq I] :
    letI := drScalar F (spScalars k[X])
    ∀ (b : Module.Basis I k[X] (hcell F W i)) (z : ℂ), aeval z d = 0 → ∀ (s : ℂ),
      ((Katz.matrix b (katz F (polyProjection d) (polyForm d) W i)).map (aeval z) -
        (aeval z (derivative d) * s) • 1).det = 0 →
      s.re ∈ Set.Ico 0 1

end NcfFacts

class NcfFacts : Prop where
  basic {R : Type} [CommRing R] [IsNoetherianRing R]
      {ι J : Type} [Fintype ι] [SmallCategory J]
      {m : ι → ℕ} {F : J ⥤ SchFT R[X]} {V : ∀ j, ι → (F.obj j).X.IdealSheafData} {d : R[X]}
      (h : NcfDiagram (Sp.map C) (polyIdeal d) m F V) (hd : d.Separable) :
    NcfFacts.Basic h.log
  regular {k : Type} [Field k] [Algebra k ℂ]
      {ι J : Type} [Fintype ι] [SmallCategory J]
      {m : ι → ℕ} {F : J ⥤ SchFT k[X]} {V : ∀ j, ι → (F.obj j).X.IdealSheafData} {d : k[X]}
      (h : NcfDiagram (Sp.map C) (polyIdeal d) m F V) (hd : d.Separable) :
    NcfFacts.Regular h.log

end OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.NcfDiagram

variable [NcfFacts] {ι J : Type} [Fintype ι] [SmallCategory J]
variable {m : ι → ℕ}

section
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable {F : J ⥤ SchFT R[X]} {V : ∀ j, ι → (F.obj j).X.IdealSheafData} {d : R[X]}
variable (h : NcfDiagram (Sp.map C) (polyIdeal d) m F V) (hd : d.Separable)

include hd

lemma solid : Solid h.log := (NcfFacts.basic h hd).solid

lemma transverse : Transverse h.log (polyProjection d) (polyForm d) :=
  (NcfFacts.basic h hd).transverse

end

variable {k : Type} [Field k] [Algebra k ℂ]
variable {F : J ⥤ SchFT k[X]} {V : ∀ j, ι → (F.obj j).X.IdealSheafData} {d : k[X]}
variable (h : NcfDiagram (Sp.map C) (polyIdeal d) m F V) (hd : d.Separable)

include hd

lemma uniform (W : Cell J) : Uniform h.log (𝟙 (Sp k[X])) W :=
  (NcfFacts.regular h hd).uniform W

lemma residue (W : Cell J) (i : ℤ) {I : Type} [Fintype I] [DecidableEq I] :
    letI := drScalar h.log (spScalars k[X])
    ∀ (b : Module.Basis I k[X] (hcell h.log W i)) (z : ℂ), aeval z d = 0 → ∀ (s : ℂ),
      ((Katz.matrix b (katz h.log (polyProjection d) (polyForm d) W i)).map (aeval z) -
        (aeval z (derivative d) * s) • 1).det = 0 →
      s.re ∈ Set.Ico 0 1 :=
  (NcfFacts.regular h hd).residue W i

end AlgebraicGeometry.NcfDiagram
