module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorSpanningStatement
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorExpansion

/-!
# Tensor spanning from a product-formula bound

Apply the product-formula bound to encoded tensor powers and decode
a basis for the resulting span. This gives the stated local and
archimedean bounds on a finite spanning family.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor Real

section

variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

lemma decode_span (D : TensorEncoding p X) {n : ℕ}
    (h : tpow D.encodedVector n ∈ Submodule.span ℂ {g | D.HasHeightBound g}) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J),
      Fintype.card J ≤ exp (Fintype.card (D.PowerIndex n) * D.ε) ∧
      ∃ (y : J → (D.PowerIndex n → X) → ℂ) (c : J → ℂ),
        (∀ j, HasBoundedTensorExpansion D.t D.x D.f D.b D.ε (y j)) ∧
        tpi (fun _ : D.PowerIndex n => D.x) = ∑ j, c j • y j := by
  obtain ⟨u,hu,e,li⟩ := exists_linearIndependent ℂ {g : (Fin n → D.EncodedIndex) → ℂ | D.HasHeightBound g}
  have := li.finite
  let := Fintype.ofFinite u
  let y := fun i : u => D.decode i.val
  have decode : tpi (fun _ : D.PowerIndex n => D.x) ∈ Submodule.span ℂ (Set.range y) := by
    have nz : (D.t.d : ℂ)^n ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast D.t.dpos.ne')
    apply (Submodule.smul_mem_iff _ nz).mp
    rw [← D.decode_encodedVector]
    have le : Submodule.span ℂ u ≤ Submodule.comap D.decode (Submodule.span ℂ (Set.range y)) :=
      Submodule.span_le.mpr fun g hg =>
        Submodule.subset_span (Set.mem_range_self (f := y) ⟨g,hg⟩)
    exact le (e.symm ▸ h)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp decode
  refine ⟨u,inferInstance,?_,?_,y,c,fun j => D.hasBoundedTensorExpansion (hu j.property),hc.symm⟩
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp D.nz
    by_contra! he
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hc
    have eq := congrFun hc (fun _ => x)
    exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hx)) eq.symm
  · refine le_trans ?_ (D.word_count D.card_encodedIndex_le)
    have count := li.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at count
    exact_mod_cast count

end

public theorem TensorSpanning.of_transferLaws [Arith.TransferLaws] : TensorSpanning := by
  classical
  intro p _ X _ _ μ t x f b ε nz pos light stable lower budget
  obtain ⟨m,length,size,room⟩ := TensorEncoding.block (X := X) t
    (log t.d + log (2 * p)) pos (sub_pos.mpr budget)
  let D : TensorEncoding p X :=
    ⟨μ,t,x,f,b,ε,m,nz,pos,length,light,stable,lower,size,room⟩
  obtain ⟨n,hn,h⟩ := D.exists_tensor_mem_span
  exact ⟨D.PowerIndex n, inferInstance, ⟨(⟨0,hn⟩, ⟨0,D.length⟩)⟩,
    inferInstance, decode_span D h⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
