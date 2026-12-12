module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs

/-!
# Multiplicity spaces for product representations

For a representation π of G × H and σ of G, the module of G-maps from σ to π
is naturally an H-representation `π.mult σ`. Keep the underlying space transparently
`σ.Hom' (π.pull (MonoidHom.inl G H))`, notably for universe-changing comparisons.
-/

@[expose] public section
noncomputable section

namespace Rep

open Module Filter
open scoped Topology

variable {R G H : Type*} [CommRing R] [Group G] [Group H]
variable (π : Rep R (G × H)) (σ : Rep R G)

/-- Action of H on π as G-maps. -/
def homInr (h : H) :
    (π.pull (MonoidHom.inl G H)).Hom' (π.pull (MonoidHom.inl G H)) where
  toLinearMap := π.ρ (1,h)
  isIntertwining' g := by
    change π.ρ (1,h) * π.ρ (g,1) = π.ρ (g,1) * π.ρ (1,h)
    rw [← map_mul, ← map_mul]
    simp

theorem homInr_apply (h : H) (v : π) : π.homInr h v = π.ρ (1,h) v := rfl

def multAction :
    Representation R H (σ.Hom' (π.pull (MonoidHom.inl G H))) where
  toFun h := Representation.IntertwiningMap.llcomp _ _ _ (π.homInr h)
  map_one' := by
    ext f v
    change π.ρ 1 (f v) = f v
    rw [map_one]; rfl
  map_mul' h h' := by
    ext f v
    change π.ρ (1,h * h') (f v) = (π.ρ (1,h) * π.ρ (1,h')) (f v)
    rw [← map_mul]
    simp

/-- Multiplicity space `Hom_G(σ,π)` with its H-action. -/
abbrev mult : Rep R H := of (π.multAction σ)

lemma mult_ρ_apply (h : H) (x : π.mult σ) (v : σ) :
    ((π.mult σ).ρ h x) v = π.ρ (1,h) (x v) := rfl

lemma mult_apply_ρ (x : π.mult σ) (g : G) (v : σ) :
    x (σ.ρ g v) = π.ρ (g,1) (x v) :=
  Representation.IntertwiningMap.isIntertwining _ _ x g v

lemma mult_apply_pair (x : π.mult σ) (g : G) (h : H) (v : σ) :
    ((π.mult σ).ρ h x) (σ.ρ g v) = π.ρ (g,h) (x v) := by
  rw [mult_ρ_apply, mult_apply_ρ, ← End.mul_apply, ← map_mul]
  simp

/-- Evaluation gives H-maps, linearly in the evaluation point. -/
def multEval : σ →ₗ[R] (π.mult σ).Hom' (π.pull (MonoidHom.inr G H)) where
  toFun v := {
    toLinearMap := { toFun := fun x => x v
                     map_add' := fun _ _ => rfl
                     map_smul' := fun _ _ => rfl }
    isIntertwining' := fun _ => rfl
  }
  map_add' v v' := by ext x; exact map_add x v v'
  map_smul' c v := by ext x; exact map_smul x c v

lemma multEval_apply (v : σ) (x : π.mult σ) :
    (π.multEval σ v) x = x v := rfl

section congr

/-- Functoriality in both arguments. -/
def multMap {π : Rep R (G × H)} {π' : Rep R (G × H)}
    {σ : Rep R G} {σ' : Rep R G}
    (f : π.Hom' π') (i : σ'.Hom' σ) :
    (π.mult σ).Hom' (π'.mult σ') where
  toFun x := {
    toLinearMap := f.toLinearMap ∘ₗ x.toLinearMap ∘ₗ i.toLinearMap
    isIntertwining' := by
      intro g
      ext v
      change f (x (i (σ'.ρ g v))) = π'.ρ (g,1) (f (x (i v)))
      rw [Representation.IntertwiningMap.isIntertwining _ _ i,
        mult_apply_ρ, Representation.IntertwiningMap.isIntertwining _ _ f]
  }
  map_add' x y := by ext v; exact map_add f (x (i v)) (y (i v))
  map_smul' c x := by ext v; exact map_smul f c (x (i v))
  isIntertwining' h := by
    ext x v
    exact Representation.IntertwiningMap.isIntertwining _ _ f (1,h) (x (i v))

variable {π σ} {π' : Rep R (G × H)} {σ' : Rep R G}

lemma multMap_apply (f : π.Hom' π') (i : σ'.Hom' σ) (x : π.mult σ) (v : σ') :
    multMap f i x v = f (x (i v)) := rfl

/-- Changing either representation. -/
def multCongr (f : π.Equiv' π') (i : σ.Equiv' σ') :
    (π.mult σ).Equiv' (π'.mult σ') where
  __ := multMap f.toIntertwiningMap i.symm.toIntertwiningMap
  invFun := multMap f.symm.toIntertwiningMap i.toIntertwiningMap
  left_inv x := by
    ext v
    change f.symm (f (x (i.symm (i v)))) = x v
    simp
  right_inv x := by
    ext v
    change f (f.symm (x (i (i.symm v)))) = x v
    simp

lemma multCongr_apply (f : π.Equiv' π') (i : σ.Equiv' σ') (x : π.mult σ) (v : σ') :
    multCongr f i x v = f (x (i.symm v)) := rfl

lemma IsEquiv.mult (h : π.IsEquiv π') (h' : σ.IsEquiv σ') :
    (π.mult σ).IsEquiv (π'.mult σ') := ⟨multCongr h.some h'.some⟩

end congr

end Rep
