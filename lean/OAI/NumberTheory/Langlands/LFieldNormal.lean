module

public import OAI.NumberTheory.Langlands.LFieldGroup
import Mathlib.Tactic.Group

/-!
# Normal closure of a located field

We include a degree bound suitable for towers Galois over a fixed base: if `F`
is normalized by `E.U` then the normal closure of `F` has degree at most
`F.d ^ E.d`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

section Core

open Subgroup

variable {G : Type*} [Group G]

private lemma core_eq (H U : Subgroup G) (h : U ≤ normalizer H) :
    H.normalCore =
      ⨅ q : G ⧸ U, H.comap (MulAut.conj q.out⁻¹).toMonoidHom := by
  ext x
  rw [mem_iInf]
  constructor
  · exact fun hx q => hx _
  · intro hx g
    let q : G ⧸ U := ↑(g⁻¹)
    have ho : g * q.out ∈ U := by
      rw [← inv_inv g]
      apply QuotientGroup.eq.mp
      exact (Quotient.out_eq q).symm
    have hx' : q.out⁻¹ * x * q.out ∈ H := by
      have : q.out⁻¹ * x * (q.out⁻¹)⁻¹ ∈ H := hx q
      rwa [inv_inv] at this
    have ht := (mem_normalizer_iff.mp (h ho) _).mp hx'
    convert ht using 1
    group

lemma index_core_le (H U : Subgroup G) (h : U ≤ normalizer H) [U.FiniteIndex] :
    H.normalCore.index ≤ H.index ^ U.index := by
  let := Fintype.ofFinite (G ⧸ U)
  rw [core_eq H U h]
  refine (index_iInf_le _).trans ?_
  have hidx (g : G) : (H.comap (MulAut.conj g).toMonoidHom).index = H.index :=
    index_comap_of_surjective H (MulAut.conj g).surjective
  simp_rw [hidx]
  simp [index_eq_card, Nat.card_eq_fintype_card]

lemma isOpen_core [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (H : OpenSubgroup G) : IsOpen (H.toSubgroup.normalCore : Set G) := by
  rw [core_eq H.toSubgroup H.toSubgroup le_normalizer, coe_iInf]
  refine isOpen_iInter_of_finite fun q => H.isOpen.preimage ?_
  exact (continuous_const.mul continuous_id').mul continuous_const

end Core

namespace LField

/-- Normal closure. -/
def normal (F : LField) : GField :=
  GField.fixed ⟨_, isOpen_core F.U⟩ F.U.toSubgroup.normalCore_normal

lemma U_normal (F : LField) :
    F.normal.U.toSubgroup = F.U.toSubgroup.normalCore := by
  rw [normal, GField.U_fixed]

lemma normal_le {F : LField} {E : GField} : F.normal ≤ E ↔ F ≤ E.toLField := by
  rw [← GField.toLField_le, ← U_le, ← U_le]
  change E.U.toSubgroup ≤ F.normal.U.toSubgroup ↔ _
  rw [U_normal, Subgroup.normal_le_normalCore]
  rfl

lemma le_normal (F : LField) : F ≤ F.normal.toLField :=
  normal_le.mp le_rfl

lemma normal_mono : Monotone normal :=
  fun _ E h => normal_le.mpr (h.trans (le_normal E))

lemma d_normal_le (F E : LField)
    (h : E.U.toSubgroup ≤ Subgroup.normalizer (F.U : Set (AbsGal ℚ))) :
    F.normal.d ≤ F.d ^ E.d := by
  have : E.U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [← index_U, U_normal, ← index_U, ← index_U]
  exact index_core_le _ _ h

end LField

end OAI.NumberTheory.Langlands
