module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Sky
public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.AcToCategory

/-!
# Lifting rows of claims, extending rows

The common criterion used to lift assembled claims from observations at positive
tester points (sky), and to compare them through their sources.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Flight

variable {M : Type}

/-- The source arrow can be extended to the row. -/
def Row.Pass {C : Type*} [Category* C] (r s : Row M C) (f : r.src ⟶ s.src) : Prop :=
  ∃ g : r ⟶ s, g.src = f

variable [GeneralizedBooleanAlgebra M]
variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]

/-- Comes from an assembly. -/
def Row.Assembled (Ω : M) (r : Row M E) : Prop :=
  ∃ K μ, Assembly Ω K μ r.cash

namespace Oracle

variable (s : Sky ι D E) (F : C ⥤ D) (Ω : M)

/-- Observe zeroth cohomology there. -/
abbrev observe (x : ι → ℚ) : D ⥤ E where
  obj := s.val x
  map := s.map x
  map_id _ := (s.test x).map_aid _
  map_comp := (s.test x).onTri_comp

/-- Positive on an upper orthant from a point strictly below 0;
observations are assemblies there. -/
def Array (r : Row M D) : Prop :=
  ∃ a, Sky.Left a ∧ r.Both (s.Lit a) ∧
    ∀ x, a ≤ x → (r.map (observe s x)).Assembled Ω


/-- Row oracle at a sky for masks over Ω. -/
structure Power : Prop where
  extend {r t : Row M C} (f : r.src ⟶ t.src) (hr : Array s Ω (r.map F))
    (ht : s.Lit 0 (F.obj t.tgt))
    (h : ∀ x, 0 ≤ x → (r.map (F ⋙ observe s x)).Pass (t.map (F ⋙ observe s x))
      ((F ⋙ observe s x).map f)) :
    ∃! g : r ⟶ t, g.src = f
  lift (r : Row M D) (hr : Array s Ω r)
    {B : C} (i : F.obj B ≅ r.src) (μ : M → ℝ) (add : Mask.Add μ)
    (budget : μ Ω ≤ len E (s.val 0 r.tgt))
    (relates : ∀ a ≤ Ω, s.Relates F (i.hom ≫ r.cash a) (μ a)) :
    ∃ (T : C) (c : M → (B ⟶ T)) (e : (Row.mk B T c).map F ≅ r), e.hom.src = i.hom

end Oracle

class OracleLaw : Prop where
  power {ι : Type} [Finite ι] {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
    [LengthComplete E] {M : Type} [GeneralizedBooleanAlgebra M]
    {s : Sky ι D E} {F : C ⥤ D}
    (p : s.Path F) (Ω : M) : Oracle.Power s F Ω

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
