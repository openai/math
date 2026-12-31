module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Bracket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Sheafify
import OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind.Internal
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous

/-!
# Large bracket coefficients are sheaves; constant for discrete targets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Large

open Sites CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {X Y Z : D.Test}

variable (D) (M : Type 1) [TopologicalSpace M]

/-- [M]. Thus the action in BigTorsor is an action of [G] with its
pointwise group structure. -/
def coeff : D.Psh where
  obj X := C(X.unop.base.space, M)
  map f := ↾fun a => a.comp (locMap f.unop)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

def constants : (Functor.const D.Testᵒᵖ).obj M ⟶ coeff D M where
  app _ := ↾fun m : M => ContinuousMap.const _ m
  naturality _ _ _ := rfl

variable [IsSite D]

theorem isSheaf_coeff : Presheaf.IsSheaf D.J (coeff D M) := by
  rw [isSheaf_iff_basic]
  intro X c s h
  obtain ⟨t, ht, hu⟩ := c.glue_space (M := M) s (fun i j Z p q e x =>
    congrArg (fun a : C(Z.base.space, M) => a x) (h i j Z p q e))
  exact ⟨t, fun i => ContinuousMap.ext (ht i),
    fun y h => hu y fun i x => congrArg (fun a : C((c.Y i).base.space, M) => a x) (h i)⟩

/-- Constant presheaf → [M] is a local bijection, thus exhibits [M]
as the constant sheaf. -/
theorem discrete_coeff [DiscreteTopology M] :
    Presheaf.IsLocallyInjective D.J (constants D M) ∧
      Presheaf.IsLocallySurjective D.J (constants D M) := by
  rw [isLocallyInjective_iff, isLocallySurjective_iff]
  constructor
  · intro X a b e
    rcases isEmpty_or_nonempty X.base.space with h | ⟨⟨x⟩⟩
    · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp h
      exact Locally.of_empty
    · have he : a = b := congrArg (fun f : C(X.base.space, M) => f x) e
      exact Locally.all fun _ _ => by rw [he]
  · intro X s
    change C(X.base.space, M) at s
    let U (m : M) : Opens X.base.space :=
      ⟨s ⁻¹' {m}, (isOpen_discrete _).preimage s.continuous⟩
    exact (Dedekind.locally_lands U (fun x => ⟨s x, rfl⟩)).mono fun _ _ ⟨m, h⟩ =>
      ⟨m, (ContinuousMap.ext h).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Large
