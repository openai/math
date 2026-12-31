module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Membership

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {R S X Y : Type} [CommRing R] [CommRing S] [CommRing X] [CommRing Y]
  [Algebra R X] [Algebra S Y]

/-- Base change of a ring of sections. -/
def CoeffBC (ρ : R →+* S) (p : X →+* Y) : Prop :=
  IsPushout (CommRingCat.ofHom ρ) (CommRingCat.ofHom (algebraMap R X))
    (CommRingCat.ofHom (algebraMap S Y)) (CommRingCat.ofHom p)

namespace CoeffBC
variable {ρ : R →+* S} {p : X →+* Y}

abbrev alg (ρ : R →+* S) (Y : Type) [CommRing Y] [Algebra S Y] :=
  ((algebraMap S Y).comp ρ).toAlgebra

theorem tower (ρ : R →+* S) (Y : Type) [CommRing Y] [Algebra S Y] :
    let _ := ρ.toAlgebra
    let _ := alg ρ Y
    IsScalarTower R S Y := by
  intro _ _
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem tower' (h : CoeffBC ρ p) :
    let _ := p.toAlgebra
    let _ := alg ρ Y
    IsScalarTower R X Y := by
  intro _ _
  unfold CoeffBC at h
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)

def linear (h : CoeffBC ρ p) :
    let _ := alg ρ Y
    X →ₗ[R] Y :=
  let _ := p.toAlgebra
  let _ := alg ρ Y
  let _ := h.tower'
  (IsScalarTower.toAlgHom R X Y).toLinearMap

theorem baseChange (h : CoeffBC ρ p) :
    let _ := ρ.toAlgebra
    let _ := alg ρ Y
    let _ := tower ρ Y
    IsBaseChange S h.linear := by
  intro _ _ _
  let := p.toAlgebra
  have := h.tower'
  exact (Algebra.isPushout_iff R S X Y).mp (CommRingCat.isPushout_iff_isPushout.mp h)

theorem mem_expand (h : CoeffBC ρ p) (hf : ρ.Flat) (M : Submodule R X) (x : X) :
    p x ∈ expand S p M ↔ (M.colon {x}).map ρ = ⊤ := by
  let := ρ.toAlgebra
  let := alg ρ Y
  have := tower ρ Y
  have : Module.Flat R S := hf
  have hlin : (⇑p) = ⇑h.linear := rfl
  rw [hlin]
  change _ ↔ (M.colon {x}).map (algebraMap R S) = ⊤
  exact mem_expand_iff (M := M) (x := x) h.baseChange

theorem localization (ρ : R →+* S) (p : X →+* Y)
    (w : p.comp (algebraMap R X) = (algebraMap S Y).comp ρ)
    (d : R) [IsLocalization.Away d X] [IsLocalization.Away (ρ d) Y] :
    CoeffBC ρ p := by
  have : IsLocalization ((Submonoid.powers d).map ρ) Y := by
    rw [Submonoid.map_powers]; infer_instance
  exact CommRingCat.isPushout_of_isLocalization ρ p w (Submonoid.powers d)

end CoeffBC
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
