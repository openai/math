module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Positive
import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Dim
import OAI.NumberTheory.Langlands.DG.LinTrans

/-!
# Full rotation
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open DG _root_.CategoryTheory Test

variable [PushLaw] {ι : Type} {S : Test ι}

lemma unique (m : S.Push) : ∃! β, Expression m β := by
  obtain ⟨_,β,b,_⟩ := PushLaw.core m
  refine ⟨β,b,fun a e => ?_⟩
  exact (lin.aligned_at rfl rfl (fun p => .of_eq ((e p).trans (b p).symm))).eq

variable [MoritaLaw]

theorem rotates : RotationLaw where
  faithful S C _ := (S.pre_embed C).faithful
  full S C _ := (S.pre_embed C).full
  smooth e := fun _ _ _ _ x y =>
    (lin.aligned_at (A := e.Packet) (B := e.Packet) rfl rfl
      (fun p => .of_eq (x.vertices y p))).eq
  expression := unique
  expressed {_ S} m {C} _ _ _ f :=
    haveI := (S.pre_embed C).full
    haveI := (S.pre_embed C).faithful
    expressed m (unique m) f
  dark {_ S} m {C} _ X :=
    haveI := (S.pre_embed C).faithful
    dim m (unique m) X

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
