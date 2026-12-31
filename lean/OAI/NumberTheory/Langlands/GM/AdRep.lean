module

public import OAI.NumberTheory.Langlands.GM.RoyalBasic
public import OAI.NumberTheory.Langlands.Placed

/-!
# Adjoint representations
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LAG

variable {n J : Type} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J]
    {G : Subgroup (Gl n ℂ)}

variable {H : Type} [Group H]

/-- Conjugation action. -/
def AdRep (r : H →* Gl J ℂ) : FRep ℂ H :=
  FRep.of (W := M J ℂ) {
    toFun := fun g => (adG (r g)).toLinearMap
    map_one' := LinearMap.ext fun X => by
      change adG (r 1) X = X
      simp [adG_apply]
    map_mul' := fun g h => LinearMap.ext fun X => by
      change adG (r (g * h)) X = adG (r g) (adG (r h) X)
      rw [map_mul]
      simp only [adG_apply,mul_inv_rev, Units.val_mul,mul_assoc] }

set_option backward.isDefEq.respectTransparency.types false in
theorem ad_algebraic [Coord ℂ H] {r : H →* Gl J ℂ} (hr : Regular ℂ r) :
    (AdRep r).Algebraic := by
  intro v a
  have : Regular ℂ (fun g => adG (r g) v) := by
    simp only [adG_apply]
    exact (hr.units_val.mul regular_const).mul hr.inv.units_val
  exact this.linear (show Matrix J J ℂ →ₗ[ℂ] ℂ from a)

theorem Placed.ad (p : Placed G) : (AdRep G.subtype).Semisimple :=
  p.algebraic (ad_algebraic regular_subtype_val)

private theorem pseudo {X Y : FRep ℂ H} (hx : X.Semisimple) (hy : Y.Semisimple)
    (f : X.Hom Y) :
    ∃ a : Y.Hom X, ∀ x, f (a (f x)) = f x := by
  obtain ⟨g,hg⟩ := hx.exists_rightInverse _ f.rangeRestrict_surjective
  obtain ⟨h,hh⟩ := hy.exists_leftInverse _ (Y.subtype_injective f.range)
  refine ⟨g.comp h, fun x => ?_⟩
  change f (g (h (Y.subtype _ (f.rangeRestrict x)))) = f x
  rw [hh]
  exact congrArg Subtype.val (hg _)

theorem Placed.pseudo_ad (p : Placed G) {r : G →* Gl J ℂ} (hr : Regular ℂ r)
    (f : M n ℂ →ₗ[ℂ] M J ℂ)
    (hf : ∀ (g : G) X, f (adG g.val X) = adG (r g) (f X)) :
    ∃ a : M J ℂ →ₗ[ℂ] M n ℂ,
      (∀ (g : G) Y, a (adG (r g) Y) = adG g.val (a Y)) ∧ ∀ X, f (a (f X)) = f X := by
  obtain ⟨a,h⟩ := pseudo p.ad (p.algebraic (ad_algebraic hr)) ⟨f, fun g => LinearMap.ext (hf g)⟩
  exact ⟨a.toLinearMap, a.isIntertwining, h⟩

/-- Retraction on Lie algebra. -/
theorem Placed.project_ad (p : Placed G) (c : HasCut G) :
    ∃ a : M n ℂ →ₗ[ℂ] M n ℂ,
      (∀ g ∈ G, ∀ X, a (adG g X) = adG g (a X)) ∧
      (∀ X, Tangent G (a X)) ∧ (∀ X, Tangent G X → a X = X) := by
  let A := AdRep G.subtype
  let lie : A.Subrep := ⟨{
    carrier := {X | Tangent G X}
    add_mem' := c.add
    zero_mem' := tangent_zero _
    smul_mem' := fun z _ h => Tangent.smul h z
  }, fun g _ h => Tangent.conj h g.property⟩
  obtain ⟨a,h⟩ := p.ad.exists_leftInverse _ (A.subtype_injective lie)
  let f := (A.subtype lie).comp a
  exact ⟨f.toLinearMap, fun g hg => Representation.IntertwiningMap.isIntertwining _ _ f (⟨g,hg⟩ : G),
    fun X => (a X).property, fun X hx => congrArg Subtype.val (h ⟨X,hx⟩)⟩

/-- Units-valued action. -/
def Shape.runner (s : Shape n J) : Gl n ℂ →* Gl J ℂ where
  toFun g := ⟨s.act g,s.act g⁻¹,s.act_mul_inv _,s.act_inv_mul _⟩
  map_one' := Units.ext s.act_one
  map_mul' _ _ := Units.ext (s.act_mul ..)

theorem runner_regular {s : Shape n J} (hs : Regular ℂ s.act) :
    Regular ℂ s.runner :=
  regular_units_iff.mpr ⟨hs, hs.comp regular_id.inv⟩

end OAI.NumberTheory.Langlands.GM
