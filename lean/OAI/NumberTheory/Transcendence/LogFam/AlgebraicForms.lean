module

public import OAI.NumberTheory.Transcendence.DiffSh.LogSubsheaf
public import OAI.NumberTheory.Transcendence.Geo.Log.Boundary
import OAI.NumberTheory.Transcendence.Geo.Log.Injective
import OAI.NumberTheory.Transcendence.Geo.Log.ResidueSpec
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.WedgeSh

/-! # Algebraic log identification -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry DiffSh.ClassicalLog

namespace LogFam

variable {S : Scheme.{0}} {ι : Type}
variable {A : LogFam (.units S)} {D : ι → A.X.IdealSheafData} {x : A.X}

lemma Boundary.free (h : A.Boundary D)
    {z : Scheme.Hom.active x D → Regular A.X.𝒪 x}
    (hz : ∀ i : Scheme.Hom.active x D, (D i).stalk x = Ideal.span {(z i).val x}) :
    Free A.log z := by
  choose w hw using fun i => h.exists_eqα (hz i)
  refine ⟨A.total.isLog x,w,?_,hw⟩
  induction h using Boundary.inductionOn with | case _ _ s =>
    refine LogSch.free_active (s.sncAt x) w (fun i => (hz i).trans ?_)
    rw [← hw]

end LogFam

namespace SnPair

variable {K : Type} [Field K] (X : SNC K)

/-- Actual log structure as strict divisor boundary. -/
lemma actualBoundary : X.family.Boundary X.D :=
  letI := LogSch.DivisorFacts.assemblyStep
  X.boundary

/-- Labels meeting a point. -/
abbrev through (x : X.bar.X) := Scheme.Hom.active x X.D

theorem algebraic_equations_exist :
    ∃ z : ∀ x, X.through x → Regular X.bar.X.𝒪 x,
      ∀ x (i : X.through x), (X.D i).stalk x = Ideal.span {(z x i).val x} := by
  choose r _ hr using fun x i => (X.snc.sncAt x).principal i
  choose z hz e using fun x i => X.bar.X.𝒪.sheets.exists_regAt (r x i)
  refine ⟨fun x i => ⟨_,hz x i⟩, fun x i => ?_⟩
  simp only [e]
  exact hr x i

private lemma detects_algebraic : Detects X.logJ.allows := by
  intro i x s t hs ht e
  refine (X.actualBoundary.vb.piece i x).eq_of_dense X.j.hom hs ht ?_
  filter_upwards [Filter.eventually_comap.mp e] with a ha
  rintro ⟨y, rfl⟩
  exact (@LogFam.Map.bijective_stalk_open _ _ _ X.logJ X.openImm
    X.logJ_strict y i).injective (ha y rfl)

/-- Upon restriction, our algebraic log forms are precisely forms generated
locally as a differential algebra by regular functions on the ambient
space and dlogs of equations of the boundary. -/
theorem algebraic_identification (z : ∀ x, X.through x → Regular X.bar.X.𝒪 x)
    (hz : ∀ x (i : X.through x), (X.D i).stalk x = Ideal.span {(z x i).val x}) :
    Identifies X.logJ.allows z :=
  X.detects_algebraic.identifies (fun _ => Units.isUnit)
    (fun x => X.actualBoundary.free (hz x))

end SnPair
end OAI.NumberTheory.Transcendence
