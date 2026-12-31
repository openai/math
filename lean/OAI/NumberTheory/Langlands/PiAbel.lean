module

public import OAI.NumberTheory.Langlands.AbelPi
public import OAI.NumberTheory.Langlands.AbelConcrete
import Mathlib.Tactic.Choose

/-!
# Products of abelian categories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {I : Type*} {C : I → Ac} [∀ i, Abel (C i)]
variable {X Y Z : Ac.pi C}

namespace Ac.pi

set_option backward.isDefEq.respectTransparency.types false in
/-- Product model. -/
def model : ModelA (Ac.pi C) where
  El X := ∀ i, El (X i)
  act f := {
    toFun := fun x i => f.coord i (x i)
    map_zero' := funext fun i => (f.coord i).map_zero
    map_add' := fun x y => funext fun i => (f.coord i).map_add (x i) (y i) }
  act_aid x := funext fun i => Mor.aid_apply (x i)
  act_seq f g x := funext fun i => Mor.seq_apply (f.coord i) (g.coord i) (x i)
  act_add f g x := funext fun i => Mor.add_apply (f.coord i) (g.coord i) (x i)

theorem eval_surj (i : I) (a : El (X i)) :
    ∃ x : model.El X, x i = a := by
  classical
  exact ⟨fun j => if h : i = j then h ▸ a else 0, dite_eq_left rfl⟩

theorem act_range (f : Mor X Y) (y : model.El Y) :
    (∃ x, model.act f x = y) ↔ ∀ i, ∃ x, f.coord i x = y i := by
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩
  · intro h
    exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩

theorem act_zero (f : Mor X Y) (x : model.El X) :
    model.act f x = 0 ↔ ∀ i, f.coord i (x i) = 0 :=
  ⟨fun h i => congrFun h i, fun h => funext h⟩

theorem lift_ker (f : Mor X Y) (i : I) (x : El (X i)) (h : f.coord i x = 0) :
    ∃ y : model.El X, model.act f y = 0 ∧ y i = x := by
  classical
  refine ⟨fun j => if h : i = j then h ▸ x else 0, (act_zero ..).2 ?_, dite_eq_left rfl⟩
  intro j
  split
  · subst j; exact h
  · exact Mor.map_zero _

theorem injective_iff (f : Mor X Y) :
    Function.Injective (model.act f) ↔ ∀ i, (f.coord i).Monic := by
  constructor
  · intro h i x y e
    obtain ⟨z, e', eq⟩ := lift_ker f i (x-y) (by rw [Mor.map_sub, e, sub_self])
    rw [← sub_eq_zero, ← eq, h (e'.trans (map_zero _).symm)]
    rfl
  · intro h _ _ e
    exact funext fun i => h i (congrFun e i)

theorem surjective_iff (f : Mor X Y) :
    Function.Surjective (model.act f) ↔ ∀ i, (f.coord i).Epic := by
  constructor
  · intro h i y
    obtain ⟨z, rfl⟩ := eval_surj (X := Y) i y
    exact (act_range f z).1 (h z) i
  · intro h y
    exact (act_range f y).2 fun i => h i _

theorem exact_iff (f : Mor X Y) (g : Mor Y Z) :
    (∀ y, model.act g y = 0 ↔ ∃ x, model.act f x = y) ↔
      ∀ i, ExactA (f.coord i) (g.coord i) := by
  constructor
  · intro h i y
    constructor
    · intro hy
      obtain ⟨y', hy', rfl⟩ := lift_ker g i y hy
      exact (act_range ..).1 ((h _).1 hy') i
    · rintro ⟨x,rfl⟩
      obtain ⟨x', rfl⟩ := eval_surj (X := X) i x
      exact (act_zero ..).1 ((h _).2 ⟨x', rfl⟩) i
  · intro h y
    rw [act_zero, act_range]
    exact forall_congr' fun i => h i _

instance : Abel (Ac.pi C) where
  model := model
  good := {
    faithful := by
      intro X Y f g h
      apply Mor.pi_ext
      intro i
      apply Mor.ext
      intro x
      obtain ⟨x', rfl⟩ := eval_surj (X := X) i x
      exact congrFun (h x') i
    hasKer := by
      intro X Y f
      choose d g di dh using fun i => Abel.good.hasKer (f.coord i)
      exact ⟨d, Ac.piMor g, (injective_iff ..).2 di, (exact_iff ..).2 dh⟩
    hasCoker := by
      intro X Y f
      choose d g di dh using fun i => Abel.good.hasCoker (f.coord i)
      exact ⟨d, Ac.piMor g, (surjective_iff ..).2 di, (exact_iff ..).2 dh⟩

    reflects := by
      intro X Y f h
      choose g g1 g2 using fun i =>
        Abel.good.reflects (f.coord i) ⟨(injective_iff f).1 h.1 i, (surjective_iff f).1 h.2 i⟩
      exact ⟨Ac.piMor g, Mor.pi_ext g1, Mor.pi_ext g2⟩
  }

end Ac.pi

theorem Mor.monic_pi_iff (f : Mor X Y) : f.Monic ↔ ∀ i, (f.coord i).Monic :=
  Ac.pi.injective_iff f

theorem Mor.epic_pi_iff (f : Mor X Y) : f.Epic ↔ ∀ i, (f.coord i).Epic :=
  Ac.pi.surjective_iff f

theorem ExactA.pi_iff (f : Mor X Y) (g : Mor Y Z) :
    ExactA f g ↔ ∀ i, ExactA (f.coord i) (g.coord i) :=
  Ac.pi.exact_iff f g

theorem ShortExactA.pi_iff (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA f g ↔ ∀ i, ShortExactA (f.coord i) (g.coord i) :=
  ⟨fun h i => ⟨f.monic_pi_iff.1 h.monic i,
    (ExactA.pi_iff ..).1 h.exact i, g.epic_pi_iff.1 h.epic i⟩,
   fun h => ⟨f.monic_pi_iff.2 fun i => (h i).monic,
     (ExactA.pi_iff ..).2 fun i => (h i).exact, g.epic_pi_iff.2 fun i => (h i).epic⟩⟩

variable (C) in
theorem Ac.eval_exact (i : I) : (Ac.eval C i).Exact :=
  fun _ _ _ _ _ h => (ShortExactA.pi_iff ..).1 h i

theorem AF.pi_exact {D : Ac} [Abel D] {F : ∀ i, AF D (C i)} (h : ∀ i, (F i).Exact) :
    (AF.pi F).Exact :=
  fun _ _ _ _ _ e => (ShortExactA.pi_iff ..).2 fun i => h i e

theorem AF.piMap_exact {D : I → Ac} [∀ i, Abel (D i)] {F : ∀ i, AF (C i) (D i)}
    (h : ∀ i, (F i).Exact) : (AF.piMap F).Exact :=
  fun _ _ _ _ _ e => (ShortExactA.pi_iff ..).2 fun i => h i (Ac.eval_exact C i e)

end OAI.NumberTheory.Langlands
