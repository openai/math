module
public import OAI.Yamabe.Manifolds.Lie.Exponential

namespace OAI

/-!
# Product Lie groups
The Lie algebra and exponential chart are products definitionally.
-/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds
open Filter Set
open scoped Topology

variable (G : Type*) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
variable (H : Type*) [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

lemma Lie.prod_ee {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a : X} {b : Y} {f : X → X} {g : Y → Y}
    (hf : ∀ᶠ x in 𝓝 a, f x = x) (hg : ∀ᶠ y in 𝓝 b, g y = y) :
    ∀ᶠ p in 𝓝 (a, b), (f p.1, g p.2) = p := by
  filter_upwards [(continuous_fst.tendsto (a, b)).eventually hf,
    (continuous_snd.tendsto (a, b)).eventually hg] with p h1 h2
  exact Prod.ext h1 h2

open Lie in
@[reducible] instance instLGroupProd : LieGroup (G × H) where
  data := {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := Lie G × Lie H
    exp p := (Lie.exp G p.1, Lie.exp H p.2)
    log p := (Lie.log G p.1, Lie.log H p.2)
    smooth_exp := ((smooth_exp G).comp smooth_id.fst).prodMk ((smooth_exp H).comp smooth_id.snd)
    smoothAt_log := by
      have hg : SmoothAt ⊤ (Lie.log G) (Prod.fst (1 : G × H)) := smoothAt_log G
      have hh : SmoothAt ⊤ (Lie.log H) (Prod.snd (1 : G × H)) := smoothAt_log H
      exact (hg.comp smoothAt_id.fst).prodMk (hh.comp smoothAt_id.snd)
    log_exp_eventually := prod_ee (log_exp_ee G) (log_exp_ee H)
    exp_log_eventually := prod_ee (exp_log_ee G) (exp_log_ee H)
    exp_add_smul s t x := Prod.ext (exp_add_smul G s t x.1) (exp_add_smul H s t x.2)
  }
  mark p := (LieGroup.mark p.1, LieGroup.mark p.2)
  valid_domain := by
    have hg := LieGroup.valid_domain (G := G)
    have hh := LieGroup.valid_domain (G := H)
    refine ⟨Prod.ext hg.one hh.one, ?_, ?_, ?_, ?_⟩
    · simp_rw [Prod.ext_iff]
      exact hg.isOpen.prod hh.isOpen
    · intro p hp
      exact ((hg.smoothAt_log (congrArg Prod.fst hp)).comp smoothAt_id.fst).prodMk
        ((hh.smoothAt_log (congrArg Prod.snd hp)).comp smoothAt_id.snd)
    · intro p hp
      exact Prod.ext (hg.exp_log (congrArg Prod.fst hp))
        (hh.exp_log (congrArg Prod.snd hp))
    · intro p hp
      exact prod_ee (hg.log_exp_eventually (congrArg Prod.fst hp))
        (hh.log_exp_eventually (congrArg Prod.snd hp))

lemma Lie.exp_prod (x : Lie G × Lie H) :
    Lie.exp (G × H) x = (Lie.exp G x.1, Lie.exp H x.2) := rfl

lemma Lie.log_prod (x : G × H) :
    Lie.log (G × H) x = (Lie.log G x.1, Lie.log H x.2) := rfl

namespace SmoothGroupHom

@[simp]
lemma dLie_fst : (fst G H).dLie = .fst ℝ _ _ :=
  dLie_unique _ _ fun _ => rfl

@[simp]
lemma dLie_snd : (snd G H).dLie = .snd ℝ _ _ :=
  dLie_unique _ _ fun _ => rfl

@[simp]
lemma dLie_inl : (inl G H).dLie = .inl ℝ _ _ :=
  dLie_unique _ _ fun _ => Prod.ext rfl (Lie.exp_zero H).symm

@[simp]
lemma dLie_inr : (inr G H).dLie = .inr ℝ _ _ :=
  dLie_unique _ _ fun _ => Prod.ext (Lie.exp_zero G).symm rfl

variable {G H}
variable {K : Type*} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
variable {L : Type*} [Group L] [TopologicalSpace L] [Space L] [LieGroup L]

@[simp]
lemma dLie_prod (f : G →G H) (g : G →G K) :
    (f.prod g).dLie = f.dLie.prod g.dLie :=
  dLie_unique _ _ fun x => Prod.ext (f.map_exp x) (g.map_exp x)

@[simp]
lemma dLie_prodMap (f : G →G H) (g : K →G L) :
    (f.prodMap g).dLie = f.dLie.prodMap g.dLie :=
  dLie_unique _ _ fun x => Prod.ext (f.map_exp x.1) (g.map_exp x.2)

end SmoothGroupHom

instance : SmoothGroup PUnit where
  smooth_mul := smooth_id.fst
  smooth_inv := smooth_id

@[reducible] instance : LieGroup PUnit where
  data := {
    toSmoothGroup := inferInstance
    toUnparameterized := inferInstance
    Lie := PUnit
    exp := id
    log := id
    smooth_exp := smooth_id
    smoothAt_log := smoothAt_id
    log_exp_eventually := .of_forall fun _ => rfl
    exp_log_eventually := .of_forall fun _ => rfl
    exp_add_smul _ _ _ := rfl
  }
  mark := id
  valid_domain := {
    one := rfl
    isOpen := by simp
    smoothAt_log _ := smoothAt_id
    exp_log _ := rfl
    log_exp_eventually _ := .of_forall fun _ => rfl
  }

end Yamabe.Manifolds

end

end

end OAI
