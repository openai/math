module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
import Mathlib.Algebra.Group.Subgroup.Finite
import OAI.NumberTheory.Langlands.Cyl

/-!
# Product action at stage levels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open Topology

variable (L : J → T.Level)

omit [B.R.NeutralTensor] [Finite J] in
/-- Full motions to stage motions. -/
def stageProj : (J → T.Z) →* ((j : J) → (L j).Z) where
  toFun z j := TimeGroup.map (L j).proj (z j)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

omit [B.R.NeutralTensor] [Finite J] in
theorem stageProj_quotient : IsQuotientMap (stageProj L) := by
  let f j := TimeGroup.map (L j).proj
  have q (j) : IsOpenQuotientMap (f j) :=
    MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (TimeGroup.isQuotientMap_map _ (L j).proj_surjective)
  have op : IsOpenMap (stageProj L) := IsOpenMap.piMap (fun j => (q j).isOpenMap)
    (Filter.Eventually.of_forall fun j => (q j).surjective)
  refine op.isQuotientMap (continuous_pi fun j => (q j).continuous.comp (continuous_apply j)) ?_
  intro z
  choose w hw using fun j => (q j).surjective (z j)
  exact ⟨w,funext hw⟩

omit [B.R.NeutralTensor] [Finite J] in
/-- Finer-to-coarser. -/
def stageLE {L M : J → T.Level} (h : L ≤ M) :
    ((j : J) → (M j).Z) →* ((j : J) → (L j).Z) where
  toFun z j := TimeGroup.map (Level.projOfLE (h j)) (z j)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

omit [B.R.NeutralTensor] [Finite J] in
theorem stageLE_comp {L M : J → T.Level} (h : L ≤ M) :
    (stageLE h).comp (stageProj M) = stageProj L :=
  MonoidHom.ext fun _ => funext fun j =>
    Prod.ext rfl (Level.projOfLE_proj (h j) _)

/-- The full product action viewed as a subaction. -/
def stagesFull (T : Tower B) (J : Type) [Finite J] :
    (T.prod J).SubRightAct (J → T.Z) where
  sub := ⊤
  action := (T.action J).restrict (fun _ _ _ _ => trivial)

theorem stagesFull_eval (p : (T.prod J).pred X) (z) :
    (T.stagesFull J).eval z p = T.act z p :=
  (T.stagesFull J).eval_of_mem z (by trivial)

theorem stagesFull_continuous [T.ProductLaws] :
    (T.stagesFull J).IsContinuous := by
  rw [SubRightAct.isContinuous_iff]
  intro X p _
  simp_rw [stagesFull_eval]
  exact T.continuous_act p

/-- Products with designated stages, with independent actions. -/
def stagesAction : (T.prod J).SubRightAct ((j : J) → (L j).Z) :=
  (T.stagesFull J).desc (stageProj L) (stageProj_quotient L).surjective

theorem stagesAction_quotient :
    (T.stagesFull J).QuotientAction (stagesAction L) (stageProj L) :=
  SubRightAct.quotientAction_desc ..

theorem stagesAction_continuous [T.ProductLaws] :
    (stagesAction L).IsContinuous :=
  stagesFull_continuous.desc _ (stageProj_quotient L)

theorem stagesAction_transition {L M : J → T.Level} (h : L ≤ M) :
    (stagesAction M).QuotientAction (stagesAction L) (stageLE h) :=
  (stagesAction_quotient M).cancel (by rw [stageLE_comp]; exact stagesAction_quotient L)

theorem stagesAction_sub :
    (stagesAction L).sub = T.stages L := by
  classical
  rw [← (stagesAction_quotient L).fix_ker]
  apply Sub.ext
  intro X p
  let H (j : J) := (TimeGroup.map (L j).proj).toMonoidHom.ker
  have ker : (stageProj L).ker = Subgroup.pi Set.univ H :=
    Subgroup.ext fun _ => funext_iff.trans (by
      simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
      rfl)
  let S : Subgroup (J → T.Z) := {
    carrier := {z | T.act z p = p}
    one_mem' := RightAct.act_one_app ..
    mul_mem' := fun {z w} hz hw => (T.act_mul z w p).trans ((congrArg _ hz).trans hw)
    inv_mem' := fun {z} hz => (congrArg _ hz).symm.trans (RightAct.act_inv_act ..) }
  rw [SubRightAct.mem_fix, and_iff_right (by trivial)]
  simp_rw [stagesFull_eval]
  change (stageProj L).ker ≤ S ↔ _
  rw [ker, Subgroup.pi_le_iff, T.mem_stages]
  apply forall_congr'
  intro j
  have here : MonoidHom.mulSingle (fun _ : J => T.Z) j = (T.here j).toMonoidHom :=
    MonoidHom.ext fun z => funext fun i => by
      change (Pi.mulSingle j z : J → T.Z) i = T.here j z i
      by_cases h : i = j <;> simp [h]
  rw [here, Subgroup.map_le_iff_le_comap, T.mem_stage]
  change (∀ z, TimeGroup.map (L j).proj z = 1 → T.actAt j z p = p) ↔ _
  refine ⟨fun h k hk => h _ (Prod.ext rfl (((L j).proj_eq_one _).mpr hk)), ?_⟩
  rintro h ⟨t,k⟩ e
  obtain rfl : t = 1 := congrArg Prod.fst e
  exact h k (((L j).proj_eq_one _).mp (congrArg Prod.snd e))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
