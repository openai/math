module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

open Opposite

variable {k : Type} [CommRing k] {D : Display k} {X Y : D.Test}

section presheaf
universe w
variable {F G : D.Testᵒᵖ ⥤ Type w}

theorem isLocallyInjective_iff (t : F ⟶ G) :
    Presheaf.IsLocallyInjective D.J t ↔
      ∀ (X : D.Test) (x y : SAt F X), asec t X x = asec t X y →
        Locally X (fun _ g => rsec F g x = rsec F g y) := by
  constructor
  · intro _ X x y e
    apply Locally.of_sieve (Presheaf.equalizerSieve_mem D.J t (X := op X) x y e)
    exact fun _ _ h => h
  · intro h
    constructor
    intro X x y e
    exact D.J.superset_covering (fun _ _ hg => Locally.holds hg) (h X.unop x y e)

theorem isLocallySurjective_iff (t : F ⟶ G) :
    Presheaf.IsLocallySurjective D.J t ↔
      ∀ (X : D.Test) (x : SAt G X),
        Locally X (fun Y g => ∃ y : SAt F Y, asec t Y y = rsec G g x) := by
  constructor
  · intro _ X x
    apply Locally.of_sieve (Presheaf.imageSieve_mem D.J t (U := op X) x)
    exact fun _ _ h => h
  · intro h
    constructor
    intro X x
    exact D.J.superset_covering (fun _ _ hg => Locally.holds hg) (h X x)

end presheaf

theorem sheafy (F : D.Psh) : Presheaf.IsSheaf D.J (sheafify D.J F) :=
  ((presheafToSheaf D.J _).obj F).property

/-- Sheafification map on sections. -/
noncomputable def ηsec (F : D.Psh) (X : D.Test) :
    SAt F X → SAt (sheafify D.J F) X :=
  asec (toSheafify D.J F) X

variable {F G : D.Psh}

@[simp] theorem rsec_ηsec (f : Y ⟶ X) (x : SAt F X) :
    rsec _ f (ηsec F X x) = ηsec F Y (rsec F f x) :=
  rsec_asec ..

theorem ηsec_eq_iff {x y : SAt F X} :
    ηsec F X x = ηsec F X y ↔ Locally X (fun _ g => rsec F g x = rsec F g y) := by
  constructor
  · exact (isLocallyInjective_iff (toSheafify D.J F)).mp inferInstance X x y
  · intro h
    exact Locally.eq (sheafy F) (h.mono (fun _ _ e => by rw [rsec_ηsec, rsec_ηsec, e]))

theorem locally_ηsec (s : SAt (sheafify D.J F) X) :
    Locally X (fun Y g => ∃ y : SAt F Y, ηsec F Y y = rsec _ g s) :=
  (isLocallySurjective_iff (toSheafify D.J F)).mp inferInstance X s

@[simp] theorem sheafifyMap_ηsec (t : F ⟶ G) (x : SAt F X) :
    asec (sheafifyMap D.J t) X (ηsec F X x) = ηsec G X (asec t X x) :=
  congrArg (fun u => asec u X x) (toSheafify_naturality D.J t).symm

@[simp] theorem sheafifyLift_ηsec (t : F ⟶ G) (hG : Presheaf.IsSheaf D.J G)
    (x : SAt F X) :
    asec (sheafifyLift D.J t hG) X (ηsec F X x) = asec t X x :=
  congrArg (fun u => asec u X x) (toSheafify_sheafifyLift D.J t hG)

theorem ext_ηsec {t u : sheafify D.J F ⟶ G} (hG : Presheaf.IsSheaf D.J G)
    (h : ∀ (X : D.Test) x, asec t X (ηsec F X x) = asec u X (ηsec F X x)) : t = u :=
  (sheafifyLift_unique D.J (toSheafify D.J F ≫ u) hG t
    (ext_asec (fun X x => h X x))).trans (sheafifyLift_unique D.J _ hG u rfl).symm

theorem sheaf_epi_iff {F G : D.Sh} (t : F ⟶ G) :
    Epi t ↔ ∀ (X : D.Test) (x : SAt G.obj X),
      Locally X (fun Y g => ∃ y : SAt F.obj Y, asec t.hom Y y = rsec G.obj g x) :=
  (Sheaf.isLocallySurjective_iff_epi t).symm.trans (isLocallySurjective_iff t.hom)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
