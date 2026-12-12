module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Comparisons of canonical bundles (statements)
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

/-- Under smoothness, this says smooth of constant relative dimension. -/
def ConstRdim (f : X ⟶ S) : Prop := ∃ n, ∀ x, f.rdim x = n

structure CanonicalSpec : Prop where
  canonical_baseChange {X Y S T : Scheme.{0}} {p : Y ⟶ X} {q : T ⟶ S}
      {f : X ⟶ S} {g : Y ⟶ T} [Smooth f] :
    IsPullback p g f q → ConstRdim f →
      (canonical g).Isomorphic (p.lineMap (canonical f))
  canonical_precomp {X Y S : Scheme.{0}} (p : Y ⟶ X) [Etale p]
      {f : X ⟶ S} [Smooth f] :
    ConstRdim f →
      (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f))
  canonical_comp {X S T : Scheme.{0}} {f : X ⟶ S} {g : S ⟶ T}
      [Smooth f] [Smooth g] :
    ConstRdim f → ConstRdim g →
      (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g))
  canonical_etale {X S : Scheme.{0}} (f : X ⟶ S) [Etale f] :
    (canonical f).Isomorphic 1
  /-- Comparison section invertible wherever p is étale. -/
  discrepancy {k : Type} [Field k] {X Y : Scheme.{0}} (p : Y ⟶ X)
      {f : X ⟶ Sp k} [Smooth f] {D : Set X} :
    NC f D → SNC (p ≫ f) (p ⁻¹' D) →
    ConstRdim f → ConstRdim (p ≫ f) →
    ∃ s : Y.Raw,
      (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)).Reg s ∧
      ∀ y, p.EtaleAt y → IsUnit (s y)

lemma constRdim (f : X ⟶ S) [Smooth f] [PreconnectedSpace X] : ConstRdim f :=
  have ⟨_, e⟩ := f.isLocallyConstant_rdim.exists_eq_const
  ⟨_, congrFun e⟩

lemma constRdim_etale (f : X ⟶ S) [Etale f] : ConstRdim f :=
  ⟨_, f.rdim_of_etale⟩

variable {f : X ⟶ S} [Smooth f]

lemma ConstRdim.baseChange {g : Y ⟶ T} {p : Y ⟶ X} {q : T ⟶ S}
    (sq : IsPullback p g f q) (h : ConstRdim f) : ConstRdim g :=
  have ⟨_, e⟩ := h
  ⟨_, fun y => (Scheme.Hom.rdim_baseChange sq y).trans (e _)⟩

lemma ConstRdim.comp {g : S ⟶ T} [Smooth g]
    (h : ConstRdim f) (h' : ConstRdim g) : ConstRdim (f ≫ g) :=
  have ⟨_, e⟩ := h
  have ⟨_, e'⟩ := h'
  ⟨_, fun x => (f.rdim_comp g x).trans (congrArg₂ _ (e _) (e' _))⟩

lemma ConstRdim.precomp (p : Y ⟶ X) [Etale p]
    (h : ConstRdim f) : ConstRdim (p ≫ f) :=
  (constRdim_etale p).comp h

namespace CanonicalSpec

variable (spec : CanonicalSpec)
include spec

variable {D : Set X}

lemma logCanonical_baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    [IsReduced S] [IsReduced T]
    (sq : IsPullback p g f q) (h : NC f D) (hr : ConstRdim f) :
    (logCanonical g (p ⁻¹' D)).Isomorphic (p.lineMap (logCanonical f D)) := by
  unfold logCanonical
  rw [map_mul]
  exact (spec.canonical_baseChange sq hr).mul (h.boundaryLine_baseChange sq)

lemma logCanonical_precomp (p : Y ⟶ X) [Etale p] [IsReduced S]
    (h : NC f D) (hr : ConstRdim f) :
    (logCanonical (p ≫ f) (p ⁻¹' D)).Isomorphic (p.lineMap (logCanonical f D)) := by
  unfold logCanonical
  rw [map_mul]
  exact (spec.canonical_precomp p hr).mul (boundaryLine_comap p h.isCartier)

lemma logCanonical_comp {g : S ⟶ T} [Smooth g] {E : Set S} [IsReduced T]
    (h : SNC f D) (h' : SNC g E) (hr : ConstRdim f) (hr' : ConstRdim g) :
    (logCanonical (f ≫ g) (D ∪ f ⁻¹' E)).Isomorphic
      (logCanonical f D * f.lineMap (logCanonical g E)) := by
  unfold logCanonical
  rw [map_mul, mul_mul_mul_comm]
  exact (spec.canonical_comp hr hr').mul (h.boundaryLine_comp h')

end CanonicalSpec

end OAI.NumberTheory.Vojta.Geometry
