module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple

/-!
# Splitting unitary representations
-/

public section

namespace OAI.NumberTheory.Langlands

open Function

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace FRep

variable {X Y : FRep ℂ G}

theorem UNITARY.of_surjective (hx : X.UNITARY) (i : X.Hom Y) (hi : Surjective i) :
    Y.UNITARY := by
  apply (UNITARY_iff _).mpr
  have key (x : X) (f : Y →ₗ[ℂ] ℂ) :
      (fun g => f (Y.ρ g (i x))) = fun g => (f.comp i.toLinearMap) (X.ρ g x) := by
    funext g
    rw [← i.comm]
    rfl
  constructor
  · intro y f
    obtain ⟨x, rfl⟩ := hi y
    rw [key]
    exact hx.isContinuous x _
  · intro y f
    obtain ⟨x, rfl⟩ := hi y
    obtain ⟨C, h⟩ := hx.bounded x (f.comp i.toLinearMap)
    refine ⟨C, fun g => ?_⟩
    exact (congrArg norm (congrFun (key x f) g)).le.trans (h g)

theorem UNITARY.of_injective (hy : Y.UNITARY) (i : X.Hom Y) (hi : Injective i) :
    X.UNITARY := by
  obtain ⟨r, hr⟩ := hy.semisimple.exists_leftInverse i hi
  exact hy.of_surjective r (fun x => ⟨i x, hr x⟩)

@[simp] theorem unitary_prod : (X.prod Y).UNITARY ↔ X.UNITARY ∧ Y.UNITARY :=
  ⟨fun h => ⟨h.of_surjective (X.fst Y) (fun x => ⟨(x, 0), rfl⟩),
    h.of_surjective (X.snd Y) (fun y => ⟨(0, y), rfl⟩)⟩,
    fun h => h.1.prod h.2⟩

namespace Class

variable {x y : Class ℂ G}

@[simp] theorem unitary_add : (x + y).UNITARY ↔ x.UNITARY ∧ y.UNITARY := by
  cases x; cases y; rw [← cl_prod, unitary_cl, unitary_prod, unitary_cl, unitary_cl]

theorem UNITARY.semisimple (hx : x.UNITARY) : x.Semisimple :=
  hx.out.semisimple

end Class
end FRep

namespace URep.Class

theorem semisimple (x : Class G) : x.toClass.Semisimple := x.unitary.semisimple

@[elab_as_elim]
theorem induction {P : Class G → Prop} (x : Class G) (zero : P 0)
    (step : ∀ (u : UDual G) (y), P y → P (u.val + y)) : P x := by
  let Q (z : FRep.Class ℂ G) := ∀ h, P ⟨z, h⟩
  refine x.semisimple.induction (P := Q) (fun _ => zero) ?_ x.unitary
  intro a b ha _ ih hab
  obtain ⟨ua, ub⟩ := FRep.Class.unitary_add.mp hab
  let v : Class G := ⟨a, ua⟩
  exact step ⟨v, v.simple_toClass.mp ha⟩ _ (ih ub)

end URep.Class
end OAI.NumberTheory.Langlands
