module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Tip
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Residual

/-! Reindexing ticket layouts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}

namespace Tip

open Rows

variable (L : Laws A a V)

variable {u : κ → ι} {v : τ → ι} (he : Function.Bijective (Sum.elim u v))

include he

private lemma copies_iso (p : ι → ℕ) {p₁ : κ → ℕ} {p₂ : τ → ℕ}
    (h₁ : p₁ = p ∘ u) (h₂ : p₂ = p ∘ v) :
    ∃ e : Copies p₁ ⊕ Copies p₂ ≃ Copies p,
      (∀ k, (e (.inl k)).1 = u k.1) ∧ (∀ k, (e (.inr k)).1 = v k.1) := by
  subst p₁; subst p₂
  exact ⟨(Equiv.sumSigmaDistrib (fun i => Fin (p (Sum.elim u v i)))).symm.trans
    (Equiv.sigmaCongr (Equiv.ofBijective _ he) (fun _ => Equiv.refl _)),
    fun _ => rfl, fun _ => rfl⟩

variable [Fintype ι] [DecidableEq ι]
include L

lemma split_all (hd : Herm A D) (N : ι → ℕ) :
    allVol V a D N = V.run a (many (N ∘ u) (N ∘ u)) (N ∘ v)
      ((D-1).submatrix (Sum.elim u v) (Sum.elim u v)) (N ∘ v) := by
  obtain ⟨e,eu,ev⟩ := copies_iso he N rfl rfl
  refine (L.reindex_rows (bound_many A le_rfl).ok (hd.sub Herm.one) e (Sum.elim u v) ?_).symm
  let f (i : ι) : Ticket n ι := .basic i (Real.sqrt (N i))⁻¹ 1
  rintro (k|k)
  · exact congrArg f (eu k)
  · exact congrArg f (ev k)

lemma split_short (hd : Herm A D) (N : ι → ℕ) (i : κ) (j : ℕ) :
    shortVol L D N (u i) j = V.run a (plan L (pivot D (u i)) (N ∘ u) i j) (N ∘ v)
      ((D-1).submatrix (Sum.elim u v) (Sum.elim u v)) (N ∘ v) := by
  classical
  let p := cutCount N (u i) j
  let q := cutCount (N ∘ u) i j
  have hu : Function.Injective u := he.1.comp Sum.inl_injective
  have h₁ : q = p ∘ u := by
    funext k
    simp [p,q,cutCount_apply,hu.eq_iff]
  have h₂ : N ∘ v = p ∘ v := by
    funext k
    have h : v k ≠ u i := fun e => Sum.inr_ne_inl (he.1 (a₁ := .inr k) (a₂ := .inl i) e)
    simp [p,cutCount_apply,h]
  obtain ⟨e,eu,ev⟩ := copies_iso he p h₁ h₂
  let e' : (Copies q ⊕ Unit) ⊕ Copies (N ∘ v) ≃ Copies p ⊕ Unit :=
    ((Equiv.sumAssoc ..).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm ..))).trans
      ((Equiv.sumAssoc ..).symm.trans (Equiv.sumCongr e (Equiv.refl _)))
  have ok : Ok A (plan L (pivot D (u i)) N (u i) j) := by
    apply Ok.more (fun _ => Ticket.ok_basic ..) (L.ok_special ..)
  refine (L.reindex_rows ok (hd.sub Herm.one) e' (Sum.elim u v) ?_).symm
  let f (i : ι) : Ticket n ι := .basic i (Real.sqrt (N i))⁻¹ 1
  rintro ((k|k)|k)
  · exact congrArg f (eu k)
  · rfl
  · exact congrArg f (ev k)

omit [Fintype ι] L in
lemma split_matrix [DecidableEq κ] [DecidableEq τ] (hd : Herm A D) :
    (D-1).submatrix (Sum.elim u v) (Sum.elim u v) =
      attach (D.submatrix u u - 1) (D.submatrix u v) (D.submatrix v v - 1) := by
  ext (i|i) (j|j) : 1 <;>
    simp only [submatrix_apply,Matrix.sub_apply,one_apply,he.1.eq_iff] <;>
    simp [attach, one_apply, hd.1.apply]

end Tip
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
