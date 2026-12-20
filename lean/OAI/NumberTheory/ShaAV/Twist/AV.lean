module

public import OAI.NumberTheory.ShaAV.Twist.Field
public import OAI.NumberTheory.ShaAV.AV.Basic

/-!
# The points of an abelian variety with action
-/

@[expose] public section
noncomputable section
namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness

variable (X : AV) {F K : Amb} (d : X.Defined F)

/-- Action by conjugating coordinates, over any field of definition. -/
def auto (d : X.Defined F) : GAction F X where
  act g := X.act g.val
  act_one := X.act_one
  act_mul g h := (d g.property).act_mul (d h.property)
  act_add g := (d g.property).act_add

lemma auto_act (g : fixer F) : (X.auto d).act g = X.act g.val := rfl

lemma auto_rest (h : F ≤ K) : (X.auto d).rest h = X.auto (d.mono h) := rfl

lemma auto_defined_iff (K : Amb) (x : X) :
    (X.auto d).Defined K x ↔ X.Rat (F ⊔ K) x := by
  rw [(d.mono le_sup_left).rat_iff]
  exact ⟨fun hx g hg => hx ⟨g, (fixes_sup.mp hg).1⟩ (fixes_sup.mp hg).2,
    fun hx g hg => hx _ (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma auto_defined_of_le (h : F ≤ K) {x : X} :
    (X.auto d).Defined K x ↔ X.Rat K x := by
  rw [auto_defined_iff, sup_eq_right.mpr h]

variable [NumberField F]

lemma auto_modest : (X.auto d).Modest :=
  Action.modest_of_coord X.coord X.coord_injective fun g => (d g.property).coord_act

lemma auto_smooth_iff {x : X} : (X.auto d).Smooth x ↔ X.Rat alg x := by
  rw [← X.auto_defined_of_le d (le_alg _)]
  refine ⟨fun hx => hx.alg, fun hx => X.auto_modest d x ?_⟩
  apply (Set.finite_singleton x).subset
  rintro _ ⟨g, hg, rfl⟩
  exact hx g hg

end SAV.AV
