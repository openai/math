module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bill.BillProduct

/-! Tolerance. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open scoped Ac
set_option autoImplicit false

variable {I : Type} [Fintype I]

def Near {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (D : Degree L) (A B : I → L) (q : I → ℝ) (c : ℝ) :=
  ∃ t, Bill D A B t (c^2) ∧ ∀ i, |t i - q i| ≤ c

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable [LengthComplete C] {X Y : C}
variable {D : Degree (Sb X)} {E : Degree (Sb Y)} {H : Degree (Sb (X ⊗ₒ Y))}
variable (hp : Duet (Sb.pair X Y) D E H)
include hp
variable {A B : I → Sb X} {q : I → ℝ} {c : ℝ}

lemma Near.pad (h : Near D A B q c) (k : Sway E ⊥ ⊤ 0 (len C Y) 0 0) :
    Near H (fun i => (A i).tensor ⊤) (fun i => (B i).tensor ⊤) q c :=
  let ⟨_,m,g⟩ := h
  ⟨_,m.pad hp k,g⟩


lemma Near.pair {J K : Type} [Fintype J] [Fintype K]
    {U V : J → Sb Y} {s : J → ℝ}
    {A' B' : K → Sb (X ⊗ₒ Y)} {q' : K → ℝ}
    (h : Near D A B q (c/2)) (k : Near E U V s (c/2)) (f : I × J ≃ K)
    (hf : ∀ i j,
      A' (f (i,j)) = (A i).tensor ⊤ ⊔ (B i).tensor (U j) ∧
      B' (f (i,j)) = (A i).tensor ⊤ ⊔ (B i).tensor (V j))
    (ht : ∀ i j, q' (f (i,j)) = q i + s j) :
    Near H A' B' q' c := by
  obtain ⟨a,m,u⟩ := h
  obtain ⟨b,n,v⟩ := k
  refine ⟨fun i => a (f.symm i).1 + b (f.symm i).2,
    (m.pair hp n f hf (by simp)).mono (by nlinarith),fun i => ?_⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective i
  dsimp only
  rw [ht,f.symm_apply_apply,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (u i) (v j)).trans_eq (add_halves c))

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
