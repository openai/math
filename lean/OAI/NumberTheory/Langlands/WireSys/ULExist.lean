module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.ULExist
import OAI.NumberTheory.Langlands.RankUL.PPUL

/-!
# Existence of rank ultraproduct wire systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

universe u
variable {C : Ac.{u}} [Tensor C] {I : Type} {U : UFrame I} {S : I → WireSys C}

section Upgrade
variable {R : RankPP C} (Q : RankPP.UL U (fun i => (S i).toRankPP) R)

theorem exists_tensor_rankUL :
    ∃ ten : TensorPP R.toRawPP,
      (∀ (Y : C) {X} (p : ∀ i, (S i).pred X),
        Q.cls (fun i => (S i).ten.cyl Y (p i)) = ten.cyl Y (Q.cls p)) ∧
      ∀ (Y : C) {X} (p : R.pred X),
        R.len (ten.cyl Y p) = R.len p * R.len (⊤ : R.pred Y) := by
  apply Q.exists_tensor
  intro Y X p
  have h := (Q.tendsto_len p).mul (Q.tendsto_len (X := Y) (fun _ => ⊤))
  rw [Q.cls_top] at h
  exact h.congr fun i => ((S i).len_cyl Y (p i)).symm

/-- Upgrade an existing rank ultraproduct by equipping it with cylinders. -/
@[instance_reducible] def wireOfRankUL : WireSys C where
  toRankPP := R
  ten := (exists_tensor_rankUL Q).choose
  len_cyl := (exists_tensor_rankUL Q).choose_spec.2
  len_unit := by
    have h := Q.tendsto_len (X := tUnit C) (fun _ => ⊤)
    rw [Q.cls_top] at h
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => (S i).len_unit.symm)

/-- Upgraded rank ultraproduct witness. -/
def UL.ofRankUL : UL U S (wireOfRankUL Q) where
  toRankUL := Q
  cls_cyl := (exists_tensor_rankUL Q).choose_spec.1

end Upgrade

theorem exists_ul [RankQuotients.{u}] (U : UFrame I) (S : I → WireSys C) (hb : Bdd U S) :
    ∃ T, Nonempty (UL U S T) := by
  obtain ⟨R, ⟨Q⟩⟩ := RankPP.Bdd.exists_ul (S := fun i => (S i).toRankPP) (U := U) hb
  exact ⟨_, ⟨UL.ofRankUL Q⟩⟩

theorem Bdd.exists_ul [RankQuotients.{u}] (hb : Bdd U S) : ∃ T, Nonempty (UL U S T) :=
  WireSys.exists_ul U S hb

end OAI.NumberTheory.Langlands.WireSys
