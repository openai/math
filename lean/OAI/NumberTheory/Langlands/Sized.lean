module

public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.Ac.Size
public import OAI.NumberTheory.Langlands.TensorDense
import OAI.NumberTheory.Langlands.WireRealizationProof
import OAI.NumberTheory.Langlands.PP.Realizes
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Size bound in wire realization
-/

namespace OAI.NumberTheory.Langlands

open Cardinal

universe u

variable {C : Ac.{u}}

private theorem size (S : PP C) (κ : Cardinal) (inf : ℵ₀ ≤ κ) (ho : #(C.Obj) ≤ κ)
    (hp : ∀ X, #(S.pred X) ≤ κ) :
    S.cat.SizeLE κ where
  obj := by
    have box (X) : #(S.Box X) ≤ κ := by
      have hi : Function.Injective (fun p : S.Box X => (p.lo, p.hi)) := by
        rintro ⟨⟩ ⟨⟩ e
        cases e
        rfl
      refine (mk_le_of_injective hi).trans ?_
      rw [mk_prod, lift_id]
      exact mul_le_of_le inf (hp X) (hp X)
    let p : C.Obj ⊕ (Σ X, S.Box X) → S.Node :=
      Sum.elim PP.Node.wire (fun x => PP.Node.interval x.2)
    have h : Function.Surjective p := by
      rintro (_|B)
      · exact ⟨.inl _,rfl⟩
      · exact ⟨.inr ⟨_,B⟩,rfl⟩
    refine (mk_le_of_surjective h).trans ?_
    rw [mk_sum, lift_id, lift_id, mk_sigma]
    exact add_le_of_le inf ho ((sum_le_mk_mul_iSup _).trans
      (mul_le_of_le inf ho (ciSup_le' box)))
  mor U V := by
    have hi : Function.Injective (fun f : Mor U V => (S.asGraph f).rel) := by
      rintro ⟨⟩ ⟨⟩ e
      cases e
      rfl
    exact (mk_le_of_injective hi).trans (hp _)

public theorem WireSys.exists_sized [Tensor C] [TensorRealization.{u}] (S : WireSys C)
    [S.Independent] [S.Complete] :
    ∃ (D : Ac.{u}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
      (_ : LengthComplete D) (F : TFun C D) (e : S.Emb F.wireSys),
      F.SubquotDense ∧ e.Surjective ∧
      ∀ κ : Cardinal, ℵ₀ ≤ κ → #(C.Obj) ≤ κ → (∀ X, #(S.pred X) ≤ κ) → D.SizeLE κ := by
  let R : S.Realization S.wire := S.realization
  obtain ⟨_,h⟩ := R.measured
  obtain ⟨_,_,m,hm⟩ := S.upgrade_realization _ R h
  exact ⟨S.cat,_,_,_,_,h.lengthComplete,m.promote,⟨R.hom,hm,h⟩,R.dense,R.surj,
    size S.toPP⟩

end OAI.NumberTheory.Langlands
