module

public import OAI.NumberTheory.Langlands.WeaveSG
public import OAI.NumberTheory.Langlands.WireSys.FlagOps
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Weaving flags in wire systems

Flags of finite second moment are a payload in any independent,
complete wire system.
-/

@[expose] public section
noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac
open OAI.NumberTheory.Langlands.Lab

namespace OAI.NumberTheory.Langlands

variable {N : Ac.{0}} [Tensor N]

namespace LatticeModifications

def flagMaterial (S : WireSys N) [S.Complete] [S.Independent] :
    SGMaterial (G := N.core) (fun X => S.Flag X) where
  act g := S.trans g
  unit := 0
  mul := S.tensor
  act_id := S.trans_refl
  act_seq g h x := S.trans_trans x g h
  act_prod g h x y := S.tensor_nat x y g h
  act_assoc x y z := S.tensor_assoc x y z
  act_swap x y := S.tensor_braid x y
  act_unit x := S.tensor_runit x

namespace KitRep

variable {K : LabelKit} (R : KitRep K N)
  (S : WireSys N) [S.Complete] [S.Independent]

omit [S.Complete] [S.Independent] in
theorem mass_unit : S.mass (R.wire K.unit) = 1 := by
  have hr := (S.rankIso R.unit).rk_apply ⊤
  simp at hr
  exact hr.trans S.mass_unit

def flags : Weaver (fun A => S.Flag (R.wire A)) :=
  (flagMaterial S).pull R

variable {A B : Lab K}

theorem flags_unit : (R.flags S).unit = 0 := by
  exact Score2.toScore_injective (S.rankIso R.unit).mapScore_zero

theorem flags_act (g : Gate A B) (x) :
    (R.flags S).act g x = S.trans (R.gate g) x := rfl

theorem flags_mul (x y) :
    (R.flags S).mul x y = S.trans (R.tensIso A B) (S.tensor x y) := rfl

variable {ι : Type*} [Fintype ι] {D : ι → Lab K} (p : Parts A D)

theorem flags_weave_scale (x : ∀ i, S.Flag (R.wire (D i))) (t : ℝ) :
    (R.flags S).weave p (fun i => (x i).scale t) =
      ((R.flags S).weave p x).scale t := by
  symm
  refine (R.flags S).weave_map _ (fun f => f.scale t) ?_ ?_ ?_ p x
  · rw [flags_unit]
    apply Score2.toScore_injective; simp
  · intro B C u v
    rw [flags_mul, flags_mul]
    simp only [WireSys.tensor, WireSys.trans, IndepPair.tensor2_scale]
    apply Score2.toScore_injective; simp
  intro B C g x
  rw [flags_act, flags_act]
  apply Score2.toScore_injective
  simp [WireSys.trans]

end KitRep
end LatticeModifications
end OAI.NumberTheory.Langlands
