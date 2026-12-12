module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.OperatorBounds
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Separable masks and diagonal supply

Parts moved/generalized from LabelMask (where see credits).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

open Tensor Interpolation
open scoped Classical

def SeparableMask (K : Type) [Field K] {S X : Type}
    (L : Layout S X) (P : X → Prop) (c : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (f : D → X → K),
    bits D ≤ c ∧ (∀ i, L.Pure (f i)) ∧
      ∀ x, ∑ i, f i x = if P x then 1 else 0

variable {K S X I : Type} [Field K]

namespace SeparableMask

variable {L : Layout S X} {P Q : X → Prop} {c d : ℝ}

lemma mono (h : SeparableMask K L P c) (e : c ≤ d) : SeparableMask K L P d := by
  obtain ⟨D,t,n,f,m,h⟩ := h
  exact ⟨D,t,n,f,m.trans e,h⟩

lemma and (h : SeparableMask K L P c) (g : SeparableMask K L Q d) :
    SeparableMask K L (fun x => P x ∧ Q x) (c+d) := by
  obtain ⟨D,_,_,f,m,h,e⟩ := h
  obtain ⟨D',_,_,f',m',h',e'⟩ := g
  refine ⟨D × D',inferInstance,inferInstance,
    fun v x => f v.1 x * f' v.2 x, by rw [bits_prod]; gcongr,
    fun v => (h _).mul (h' _), fun x => ?_⟩
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  by_cases hx : P x <;> simp [e,e',hx]

lemma all [Fintype I] {P : I → X → Prop}
    (h : ∀ i, SeparableMask K L (P i) c) :
    SeparableMask K L (fun x => ∀ i, P i x) (Fintype.card I * c) := by
  suffices ∀ s : Finset I, SeparableMask K L (fun x => ∀ i ∈ s, P i x) (s.card * c) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ _ => 1,
      by simp [bits_subsingleton], fun _ => L.pure_const _, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm _ c]
    exact (h i).and ih

variable [Finite X] {s : Finset S}

lemma supply (h : SeparableMask K L P c) (hL : L.supp ⊆ s) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
      bits D ≤ c ∧ (stations s D).Res (shared _ _ K) L (fun x => if P x then 1 else 0) := by
  obtain ⟨D,t,n,f,m,h,e⟩ := h
  refine ⟨D,t,n,m,?_⟩
  have u (i) : L.Res (fun _ => 1) L (f i) := by
    simpa using Layout.res_pull_mul (fun _ => 1) L.local_id (h i)
  have g := Layout.res_sum_shared s hL hL u
  rw [funext e] at g
  apply Layout.Res.trans _ g
  have := Layout.res_pull (shared _ _ K) (Layout.local_snd L (stations s D))
  convert this using 1
  ext; simp

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

lemma cost (h : SeparableMask K L P c) (hL : L.supp ⊆ s) (p : Price K S) :
    Fits p (tensorObj L (fun x => if P x then 1 else 0)) (wid p s * c) := by
  obtain ⟨D,_,_,m,g⟩ := h.supply hL
  apply Fits.res _ (show (tensorObj (stations s D) (shared _ _ K)).Res
    (tensorObj L _) from g)
  intro _
  exact (p.label _).trans_le (mul_le_mul_of_nonneg_left m (wid_nonneg p s))

end SeparableMask

lemma stencil (r : ℕ) (z : Fin (2*r+1) → K) (inj : Function.Injective z)
    (nz : ∀ i, z i ≠ 0) :
    ∃ a : Fin (2*r+1) → K, ∀ t : ℤ, |t| ≤ r →
      ∑ i, a i * z i ^ t = if t = 0 then 1 else 0 := by
  let M := Matrix.vandermonde z
  have hM : M⁻¹ * M = 1 := M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr <|
    Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  let a : Fin (2*r+1) := ⟨r,by omega⟩
  refine ⟨fun i => M⁻¹ a i * z i ^ (r:ℤ), fun t ht => ?_⟩
  rw [abs_le] at ht
  let b : Fin (2*r+1) := ⟨(r+t).toNat,by omega⟩
  have hb : (b.val : ℤ) = r + t := by simp [b]; omega
  simp only [mul_assoc, ← zpow_add₀ (nz _)]
  simp only [← hb, zpow_natCast]
  change (M⁻¹ * M) a b = _
  rw [hM, Matrix.one_apply]
  congr 1
  rw [Fin.ext_iff]
  change (r = b.val) = _
  exact propext (by omega)

lemma array (K : Type) [Field K] [Infinite K] (r : ℕ) :
    ∃ z a : Fin (2*r+1) → K, (∀ i, z i ≠ 0) ∧ ∀ t : ℤ, |t| ≤ r →
      ∑ i, a i * z i ^ t = if t = 0 then 1 else 0 := by
  let R := ({0} : Set K)ᶜ
  have : Infinite R := (Set.finite_singleton _).infinite_compl.to_subtype
  let e := Infinite.natEmbedding R
  obtain ⟨a,h⟩ := stencil r (fun i => (e i).1)
    (Subtype.val_injective.comp (e.injective.comp Fin.val_injective)) (fun i => (e i).2)
  exact ⟨_,a,fun i => (e i).2,h⟩

lemma detector : Detector where
  stencil _ _ := stencil
  separate K _ _ I _ _ r := by
    let o : I := Classical.ofNonempty
    obtain ⟨z,a,nz,h⟩ := array K r
    refine ⟨fun j i l => (if i = o then a j else 1) * z j ^ l, fun x hx => ?_⟩
    rw [← h _ hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_mul_distrib]
    have e (s : Finset I) : ∏ i ∈ s, z j ^ x i = z j ^ ∑ i ∈ s, x i := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ (nz _),ih]
    simp [e]

end OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
