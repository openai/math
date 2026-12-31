module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bill
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-! Bill combinations on subobject lattices. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open scoped Ac
set_option autoImplicit false
namespace Bill

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable [LengthComplete C] {X Y : C}
variable {D : Degree (Sb X)} {E : Degree (Sb Y)} {H : Degree (Sb (X ⊗ₒ Y))}
variable (hp : Duet (Sb.pair X Y) D E H)
include hp

variable {I K : Type} [Fintype I] [Fintype K]
variable {A B : I → Sb X} {t : I → ℝ} {w : ℝ} {A' B' : K → Sb (X ⊗ₒ Y)}
variable {t' : K → ℝ}

lemma lex {J : I → Type} [∀ i, Fintype (J i)]
    {U V : ∀ i, J i → Sb Y} {s : ∀ i, J i → ℝ} {v : I → ℝ}
    (h : Bill D A B t w) (k : ∀ i, Bill E (U i) (V i) (s i) (v i))
    (f : Sigma J ≃ K)
    (hf : ∀ i j,
      A' (f ⟨i,j⟩) = (A i).tensor ⊤ ⊔ (B i).tensor (U i j) ∧
      B' (f ⟨i,j⟩) = (A i).tensor ⊤ ⊔ (B i).tensor (V i j))
    (ht : ∀ i j, t' (f ⟨i,j⟩) = t i + s i j)
    {c} (hc : ∀ (r : I → ℝ), (∑ i, r i) = rk (⊤ : Sb X) →
      (∀ i, rk (B i) - rk (A i) = r i) →
      (∑ i, r i * v i) = rk (⊤ : Sb X) * c) :
    Bill H A' B' t' (w+c) := by
  convert (h.graft hp k hc).equiv f.symm using 1 <;>
    funext j <;> obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective j <;>
    rw [Function.comp_apply, f.symm_apply_apply]
  · rw [(hf i j).1,sup_comm,← IndepPair.rect_top,Sb.rect_eq_tensor,Sb.rect_eq_tensor]
  · rw [(hf i j).2,sup_comm,← IndepPair.rect_top,Sb.rect_eq_tensor,Sb.rect_eq_tensor]
  · exact ht i j

lemma pair {J : Type} [Fintype J]
    {U V : J → Sb Y} {s : J → ℝ} {v : ℝ}
    (h : Bill D A B t w) (k : Bill E U V s v) (f : I × J ≃ K)
    (hf : ∀ i j,
      A' (f (i,j)) = (A i).tensor ⊤ ⊔ (B i).tensor (U j) ∧
      B' (f (i,j)) = (A i).tensor ⊤ ⊔ (B i).tensor (V j))
    (ht : ∀ i j, t' (f (i,j)) = t i + s j) :
    Bill H A' B' t' (w+v) :=
  h.lex hp (fun _ => k) ((Equiv.sigmaEquivProd _ _).trans f) hf ht
    (fun _ hr _ => by rw [← Finset.sum_mul,hr])

lemma pad (h : Bill D A B t w) (k : Sway E ⊥ ⊤ 0 (len C Y) 0 0) :
    Bill H (fun i => (A i).tensor ⊤) (fun i => (B i).tensor ⊤) t w := by
  rw [← add_zero w]
  refine h.pair hp (single k (by simp)) (Equiv.prodPUnit I) (fun i _ => ?_)
    (fun _ _ => (add_zero _).symm)
  have le : A i ≤ B i :=
    let ⟨_,_,_,_,_,_,m⟩ := h
    (m i).choose
  exact ⟨by simp,(sup_eq_right.mpr (Sb.tensor_mono le le_rfl)).symm⟩

end Bill

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
