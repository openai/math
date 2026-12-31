module

public import OAI.NumberTheory.Langlands.Reel.Chorus
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# The hidden representation is geometric

We exhibit it as a quotient of a sum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Chorus
open LinearMap Module

variable {k G : Type} [NormedField k] [Group G] [TopologicalSpace G]
    {X : FRep k G} {m n : ℕ} (c : Fin m → X.Z1)


variable (x : Basis (Fin n) k X)

abbrev source (n : ℕ) := X.prod <|
  ((1 : FRep k G).copies n).prod (FRep.pi fun i => (c i).extension)

def projection : (source c n).Hom (Y c) where
  toFun w := (w.1 + ∑ i, (w.2.2 i).1,x.equivFun.symm w.2.1, fun i => (w.2.2 i).2)
  map_add' := by
    rintro ⟨a,b,u⟩ ⟨a',b',u'⟩
    refine Prod.ext ?_ (Prod.ext (map_add _ _ _) rfl)
    change a+a'+∑ i, ((u i).1 + (u' i).1) = (a + ∑ i, _) + (a'+∑ i, _)
    rw [Finset.sum_add_distrib]
    abel
  map_smul' := by
    rintro r ⟨a,b,u⟩
    refine Prod.ext ?_ (Prod.ext (map_smul _ _ _) rfl)
    change r • a + ∑ i, r • (u i).1 = r • (a + ∑ i, _)
    rw [smul_add,Finset.smul_sum]

  isIntertwining' g := by
    apply LinearMap.ext
    rintro ⟨a,b,u⟩
    refine Prod.ext ?_ rfl
    change X.ρ g a + ∑ i, (X.ρ g (u i).1 + (u i).2 • (c i) g) =
      X.ρ g (a + ∑ i, (u i).1) + C c g (fun i => (u i).2)
    rw [Finset.sum_add_distrib,map_add,map_sum,C_sum,add_assoc]

lemma projection_surj : Function.Surjective (projection c x) := by
  rintro ⟨a,b,z⟩
  refine ⟨(a,x.equivFun b,fun i => (0,z i)),Prod.ext ?_
    (Prod.ext (x.equivFun.symm_apply_apply b) rfl)⟩
  change a + ∑ _ : Fin m, (0 : X) = a
  simp


theorem geometric [PeriodRings] [GeoAPI] {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type} [Field F] [NumberField F] {X : FRep (QpBar ℓ) (AbsGal F)}
    (c : Fin m → X.Z1) (h : X.Geometric) (ex : ∀ j, (c j).extension.Geometric) :
    (Y c).Geometric := by
  have cp : ((1 : FRep (QpBar ℓ) (AbsGal F)).copies X.dim).Geometric :=
    FRep.geometric_pi_iff.mpr (fun _ => FRep.geometric_one)
  have s : (source c X.dim).Geometric := h.prod (cp.prod (FRep.geometric_pi_iff.mpr ex))
  exact s.of_subquotient (FRep.Hom.isSubquotient (projection c _) (projection_surj c (finBasis _ X)))

end OAI.NumberTheory.Langlands.Reel.Chorus
