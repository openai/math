module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import OAI.NumberTheory.Langlands.WireSys.Act
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.Continuity

/-!
# Transport and quotient of actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace RightAct

variable {C : Ac} [Tensor C] {S T : WireSys C} {G H : Type*} {X : C}

section Transport
variable [Monoid G] (a : T.RightAct G) (f : S.Emb T) (h : a.Stable f.range)

/-- Transport to a system embedded as an invariant subsystem. -/
def along : S.RightAct G where
  act g := ((a.act g).comp f).liftThrough f
    (Emb.range_le_iff.mpr fun p => h g (f.app_mem_range p))
  act_one := by
    apply (Emb.comp_inj_right f).mp
    rw [Emb.comp_liftThrough, act_one, Emb.id_comp, Emb.comp_id]
  act_mul g k := by
    apply (Emb.comp_inj_right f).mp
    rw [← Emb.comp_assoc, Emb.comp_liftThrough, Emb.comp_liftThrough,
      Emb.comp_assoc, Emb.comp_liftThrough, act_mul, Emb.comp_assoc]

@[simp] theorem app_along (g : G) (p : S.pred X) :
    f ((a.along f h).act g p) = a.act g (f p) :=
  Emb.app_liftThrough ..

theorem IsContinuous.along [TopologicalSpace G] {a : T.RightAct G} (ha : a.IsContinuous)
    (h : a.Stable f.range) : (a.along f h).IsContinuous := by
  intro X p
  apply f.isometry.isEmbedding.continuous_iff.mpr
  simpa only [Function.comp_def, app_along] using ha (f p)

end Transport

section Desc
open Function Topology

variable [Group G] [Group H]
variable (a : S.RightAct G) (r : G →* H)

theorem act_eq_of_apply_eq {p : S.pred X} (hp : (a.fix r.ker).mem p)
    {g k : G} (h : r g = r k) :
    a.act g p = a.act k p := by
  have d : g * k⁻¹ ∈ r.ker := by
    change r (g * k⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  simpa only [← act_mul_app, inv_mul_cancel_right] using congrArg (a.act k).app (hp _ d)

theorem stable_fix_ker : a.Stable (a.fix r.ker) := by
  intro g X p hp k hk
  change r k = 1 at hk
  rw [← act_mul_app]
  exact a.act_eq_of_apply_eq r hp (by rw [map_mul, hk, mul_one])

variable (hr : Surjective r) (hf : a.fix r.ker = ⊤)

include hr hf in
private theorem act_choose (x : H) (g : G) (h : x = r g) :
    a.act (hr x).choose = a.act g :=
  Emb.ext fun _ => a.act_eq_of_apply_eq r (by rw [hf]; trivial)
    ((hr x).choose_spec.trans h)

/-- Descend to a quotient group. -/
def desc : S.RightAct H where
  act x := a.act (hr x).choose
  act_one := by rw [a.act_choose r hr hf 1 1 (map_one r).symm, act_one]
  act_mul x y := by
    rw [← act_mul]
    exact a.act_choose r hr hf _ _ (by rw [map_mul, (hr x).choose_spec, (hr y).choose_spec])

@[simp] theorem act_desc (g : G) : (a.desc r hr hf).act (r g) = a.act g :=
  a.act_choose r hr hf _ _ rfl

theorem isContinuous_desc [TopologicalSpace G] [TopologicalSpace H]
    (ha : a.IsContinuous) (hq : IsQuotientMap r) :
    (a.desc r hr hf).IsContinuous := by
  intro X p
  apply hq.continuous_iff.mpr
  simp only [Function.comp_def, act_desc]
  exact ha p

end Desc
end RightAct
end OAI.NumberTheory.Langlands.WireSys
