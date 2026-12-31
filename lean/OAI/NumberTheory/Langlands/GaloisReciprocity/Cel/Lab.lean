module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mixed
public import OAI.NumberTheory.Langlands.OpenSubgroup

/-!
# Cell labelling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

universe u

/-- A label quotient on an open subgroup. -/
structure Lab where
  G : Type u
  [G_Group : Group G]
  [G_TopologicalSpace : TopologicalSpace G]
  [G_IsTopologicalGroup : IsTopologicalGroup G]
  [G_CompactSpace : CompactSpace G]
  [G_T2Space : T2Space G]
  [G_SecondCountableTopology : SecondCountableTopology G]
  [G_MeasurableSpace : MeasurableSpace G]
  [G_BorelSpace : BorelSpace G]
  H : Type u
  [H_Group : Group H]
  [H_TopologicalSpace : TopologicalSpace H]
  [H_IsTopologicalGroup : IsTopologicalGroup H]
  [H_CompactSpace : CompactSpace H]
  [H_T2Space : T2Space H]
  [H_SecondCountableTopology : SecondCountableTopology H]
  [H_MeasurableSpace : MeasurableSpace H]
  [H_BorelSpace : BorelSpace H]
  A : OpenSubgroup G
  q : A →ₜ* H
  onto : Surjective q

attribute [instance] Lab.G_Group
attribute [instance] Lab.G_TopologicalSpace
attribute [instance] Lab.G_IsTopologicalGroup
attribute [instance] Lab.G_CompactSpace
attribute [instance] Lab.G_T2Space
attribute [instance] Lab.G_SecondCountableTopology
attribute [instance] Lab.G_MeasurableSpace
attribute [instance] Lab.G_BorelSpace
attribute [instance] Lab.H_Group
attribute [instance] Lab.H_TopologicalSpace
attribute [instance] Lab.H_IsTopologicalGroup
attribute [instance] Lab.H_CompactSpace
attribute [instance] Lab.H_T2Space
attribute [instance] Lab.H_SecondCountableTopology
attribute [instance] Lab.H_MeasurableSpace
attribute [instance] Lab.H_BorelSpace

namespace Lab

variable (L : Lab.{u})

def raw (g : L.G) : L.H ⊕ Unit :=
  if hg : g ∈ L.A then .inl (L.q ⟨g, hg⟩) else .inr ()

abbrev Cell : Type u := Set.range L.raw

def label : L.G → L.Cell := Set.rangeFactorization _

def r : ℝ := L.A.toSubgroup.index

def extend {T : Type*} (f : L.H → T) (blank : T) : L.G → T :=
  fun x => Sum.elim f (fun _ => blank) (L.raw x)

def contrast : L.G → ℂ := L.extend (fun _ => (L.r : ℂ) - 1) (-1)

end Lab

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
