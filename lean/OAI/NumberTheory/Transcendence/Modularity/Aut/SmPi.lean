module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs

/-! # Pointwise products of representations
-/

@[expose] public section
noncomputable section

namespace Rep


variable {R G ι : Type*} [CommRing R] [Group G]
  (σ : ι → Rep R G)

def piAction : Representation R G (∀ i, σ i) where
  toFun g := LinearMap.pi fun i => (σ i).ρ g ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => funext fun i => DFunLike.congr_fun (map_one (σ i).ρ) (x i)
  map_mul' g h := LinearMap.ext fun x => funext fun i =>
    DFunLike.congr_fun (map_mul (σ i).ρ g h) (x i)

/-- Product of representations. -/
abbrev pi : Rep R G := .of (piAction σ)

lemma pi_ρ_apply (g : G) (x : pi σ) (i : ι) :
    ((pi σ).ρ g x) i = (σ i).ρ g (x i) := rfl

def piProj (i : ι) : (pi σ).Hom' (σ i) where
  toLinearMap := LinearMap.proj i
  isIntertwining' _ := rfl

@[simp] lemma piProj_apply (i : ι) (x : pi σ) : piProj σ i x = x i := rfl

variable {σ} {τ : ι → Rep R G} {V : Rep R G}

def piLift (f : ∀ i, V.Hom' (σ i)) : V.Hom' (pi σ) where
  toLinearMap := LinearMap.pi fun i => (f i).toLinearMap
  isIntertwining' g := LinearMap.ext fun x => funext fun i =>
    (f i).isIntertwining _ _ g x

@[simp] lemma piLift_apply (f : ∀ i, V.Hom' (σ i)) (x : V) (i : ι) :
    piLift f x i = f i x := rfl

def piMap (f : ∀ i, (σ i).Hom' (τ i)) : (pi σ).Hom' (pi τ) :=
  piLift fun i => (f i).comp (piProj σ i)

@[simp] lemma piMap_apply (f : ∀ i, (σ i).Hom' (τ i)) (x : pi σ) (i : ι) :
    piMap f x i = f i (x i) := rfl

end Rep
