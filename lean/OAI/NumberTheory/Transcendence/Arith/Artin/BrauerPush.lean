module

public import OAI.NumberTheory.Transcendence.Arith.Artin.ScalarAction
public import OAI.NumberTheory.Transcendence.Arith.Artin.Open

/-!
# Push and pull of representations of finite groups

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {G' : Type} [Group G'] [TopologicalSpace G'] [DiscreteTopology G'] [Finite G']
  {G'' : Type} [Group G''] [TopologicalSpace G''] [DiscreteTopology G''] [Finite G'']
  (A : Artin k G) (B : Artin k G') (f : G →* G')

abbrev pull (B : Artin k G') (f : G →* G') : Artin k G :=
  B.comp f continuous_of_discreteTopology

abbrev push (A : Artin k G) (f : G →* G') : Artin k G' :=
  A.coind f (fun _ _ => isOpen_discrete _)

abbrev pushSub {H : Subgroup G} (W : Artin k H) : Artin k G :=
  W.fromOpen (isOpen_discrete _)


omit [Finite G] [DiscreteTopology G'] [Finite G'] in
theorem irred_pull (hf : Function.Surjective f) :
    (B.pull f).Irred ↔ B.Irred :=
  B.irred_comp _ _ hf

omit [DiscreteTopology G] [Finite G] in
theorem Acts.push {A : Artin k G} {x : G} {c : k} (h : A.Acts x c)
    (hc : f x ∈ Subgroup.center G') : (A.push f).Acts (f x) c := by
  rw [acts_iff]
  intro v
  refine Subtype.ext (funext fun t => ?_)
  change v.val (t * f x) = c • v.val t
  rw [Subgroup.mem_center_iff.mp hc t, v.prop, h.apply]

variable [CharZero k]

theorem pair_push_left : (A.push f).pair B = A.pair (B.pull f) :=
  pair_coind ..

omit [CharZero k] [Finite G] in
theorem pair_push_right : B.pair (A.push f) = (B.pull f).pair A :=
  pair_coind_right ..

omit [Finite G] in
theorem character_push_push (f' : G' →* G'') :
    ((A.push f).push f').character = (A.push (f'.comp f)).character :=
  character_coind_trans _ _ _ continuous_of_discreteTopology _ _ continuous_of_discreteTopology

omit [Finite G] in
theorem character_pull_push (hf : Function.Surjective f) :
    ((B.pull f).push f).character = B.character :=
  character_coind_comp_of_surjective _ _ _ _ hf

theorem isAdditive_character_push :
    IsAdditive (fun A : Artin k G => (A.push f).character) :=
  isAdditive_character_coind _ _ continuous_of_discreteTopology

theorem character_push_congr {A A' : Artin k G} (h : A.character = A'.character) :
    (A.push f).character = (A'.push f).character :=
  (isAdditive_character_push f).congr h

omit [Finite G] in
/-- Induction factors through any subgroup containing the image. -/
theorem exists_pushSub (H : Subgroup G') (hf : f.range ≤ H) :
    ∃ W : Artin k H, (A.push f).character = W.pushSub.character := by
  let f' := f.codRestrict H (fun x => hf ⟨x,rfl⟩)
  exact ⟨A.push f', (A.character_push_push f' H.subtype).symm⟩

omit [Finite G] in
theorem character_through (f' : G' →* G'') (g : G →* G'')
    (he : ∀ x, f' (f x) = g x) (hf : Function.Surjective f) :
    ((B.pull f).push g).character = (B.push f').character := by
  rw [← show f'.comp f = g from MonoidHom.ext he, ← character_push_push]
  exact character_push_congr _ (character_pull_push _ _ hf)


variable {M : Type*} [AddCommMonoid M]

omit [Finite G] [Finite G'] [CharZero k] in
private theorem IsAdditive.compose {d : Artin k G' → M} (hd : IsAdditive d)
    {F : Artin k G → Artin k G'} (hF : IsAdditive (fun A => (F A).character)) :
    IsAdditive (fun A => d (F A)) where
  base := by
    rw [← hd.base]
    exact hd.congr (hF.base.trans character_null.symm)
  congr e := hd.congr (hF.congr e)
  prod A A' := by
    rw [← hd.prod]
    exact hd.congr ((hF.prod ..).trans (character_prod ..).symm)

theorem IsAdditive.compPush {d : Artin k G' → M} (hd : IsAdditive d) :
    IsAdditive (fun A => d (A.push f)) :=
  hd.compose (isAdditive_character_push f)

omit [Finite G] [Finite G'] [CharZero k] in
theorem IsAdditive.compPull {d : Artin k G → M} (hd : IsAdditive d) :
    IsAdditive (fun B => d (B.pull f)) where
  base := hd.base
  congr e := hd.congr (funext fun _ => congrFun e _)
  prod B B' := hd.prod (B.pull f) (B'.pull f)

end Artin

end OAI.NumberTheory.Transcendence
