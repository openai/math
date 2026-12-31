module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Alignment: two operator lists have the same one-copy ranks -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {ι : Type} {H : Bool → A}

/-- Rank matching for arbitrary finite sums (can repeat indices). -/
def Aligned (op : ∀ s, ι → Mor (H s) (H s)) : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → ι) {Y Z : A} (f : I → Mor Y Z)
     (a b : Bool),
    (len A).rk (∑ i, op a (x i) ⊗ₐ f i) =
    (len A).rk (∑ i, op b (x i) ⊗ₐ f i)

def point (op : ∀ s, ι → Mor (H s) (H s)) (s) (i : Option ι) : Mor (H s) (H s) :=
  i.elim (aid _) (op s)

variable {op : ∀ s, ι → Mor (H s) (H s)} {α : Type}

theorem Aligned.reindex (h : Aligned op) (p : α → ι) :
    Aligned (fun s => op s ∘ p) :=
  fun _ _ x _ _ f a b => h _ (p ∘ x) f a b

theorem Aligned.len_eq (h : Aligned op) (i : ι) (hi : ∀ s, op s i = aid _) (a b : Bool) :
    len A (H a) = len A (H b) := by
  rw [← (len A).iso (tRUnit _), ← (len A).iso (tRUnit (H b))]
  have t := h Unit (fun _ => i) (fun _ => aid (tUnit A)) a b
  rw [show (Finset.univ : Finset Unit) = {()} from by ext; simp,
    Finset.sum_singleton, Finset.sum_singleton] at t
  simpa [hi] using t

theorem Aligned.tensor (h : Aligned op) {V : A} (f : ι → Mor V V) :
    Aligned (fun s i => op s i ⊗ₐ f i) := by
  intro I _ x Y Z g a b
  have e (s) :
      (len A).rk (∑ i, (op s (x i) ⊗ₐ f (x i)) ⊗ₐ g i) =
        (len A).rk (∑ i, op s (x i) ⊗ₐ (f (x i) ⊗ₐ g i)) := by
    rw [← (len A).rk_seq_monic _ (tAssoc ..).hom_monic,
      ← (len A).rk_epic_seq (tAssoc ..).hom_epic (∑ i, op s (x i) ⊗ₐ (f (x i) ⊗ₐ g i)),
      Mor.sum_seq, Mor.seq_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    strings
  rw [e, e]
  exact h _ x _ a b

end OAI.NumberTheory.Langlands.Law.Swap
