module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Projective
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-! # Projective Kähler forms on schemes -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open CategoryTheory AlgebraicGeometry PSpace

variable {S : Scheme.{0}} (s : S.pt ℂ)

section ProjectiveSpace

variable (ι : Type) [Finite ι]

lemma pureDim_rel : PureDim ((rel ι S).pt s) (Nat.card ι - 1) := by
  let e : Chart ((rel ι S).pt s) (CP ι) :=
    RegChart.ofHomeomorph (Scheme.anFstHomeomorph (PSpace ι) s)
      Scheme.holAt_anFstHomeomorph Scheme.holAt_anFstHomeomorph_symm
  intro x
  exact (e.hasDim_iff (x := x) trivial).mp (CP.pureDim ..)

def relForm : KForm ((rel ι S).pt s) :=
  (projectiveForm ι).pull (Scheme.anFstHomeomorph (PSpace ι) s)
    (HolEmbedding.ofHomeomorph _
      Scheme.holAt_anFstHomeomorph Scheme.holAt_anFstHomeomorph_symm).holImmersion

end ProjectiveSpace

variable {X Y : SFT S} {ι : Type} [Finite ι]

lemma holImmersion_an [Smooth X.π] (e : X ⟶ Y) [IsClosedImmersion e.hom] :
    HolImmersion (e.an s) :=
  (e.hom.holEmbedding_an e.over).holImmersion

lemma projective_of_rel (e : X ⟶ rel ι S) [IsClosedImmersion e.hom] :
    IsProjective X.π :=
  (isProjective_iff_rel X).mpr ⟨ι, inferInstance, e, inferInstance⟩

lemma pureDim_pt [Smooth X.π] {d : ℕ} (hd : ∀ x, X.π.rdim x = d) :
    PureDim (X.pt s) d :=
  fun x => hd _ ▸ X.π.hasDim_an x

lemma projective_kForm {A : Scheme.{0}} (f : A ⟶ S) [Smooth f] [IsProjective f] :
    Nonempty (KForm (f.An s)) := by
  obtain ⟨ι, _, e, he⟩ := IsProjective.embedding (f := f)
  exact ⟨(projectiveForm ι).pull _ (e.holEmbedding_of_prod f).holImmersion⟩

end OAI.NumberTheory.Transcendence.Analytic.Kahler
