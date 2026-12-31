module

public import OAI.NumberTheory.Langlands.Shutter.Facets

/-! Finite products of compatible shutter coverings -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Shutter
attribute [local instance] Ranked.completeLattice

variable {C : Ac} [Abel C] {X : C} [Ranked (Sb X)] [RankCC (Sb X)]
variable {ι : Type*} {α : ι → Type*} {s : ∀ i, α i → Shutter X}

lemma cover_product [Finite ι] (h : ∀ i j a b, (s i a).Compat (s j b))
    (k : ∀ i, ⨆ a, (s i a).lit = ⊤) :
    (⨆ a : ∀ i, α i, ⨅ i, (s i (a i)).lit) = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  let W := ⨆ a : ∀ i, α i, ⨅ i, (s i (a i)).lit
  suffices ∀ (t : Finset ι) U, (∀ i b, (s i b).Keeps U) →
      (∀ i ∉ t, ∃ b, U ≤ (s i b).lit) → U ≤ W from
    top_unique (this Finset.univ _ (fun _ _ => keeps_top _) (by simp))
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro U _ l
    choose a e using (fun i => l i (Finset.notMem_empty _))
    exact le_iSup_of_le a (le_iInf e)
  | @insert i t _ ih =>
    intro U r l
    have g := inf_iSup_lit (h i i) (r i)
    rw [k,inf_top_eq] at g
    rw [g]
    refine iSup_le fun b => ih _ (fun j c => (r j c).inf (h j i c b).1) ?_
    intro j hj
    by_cases e : j = i
    · subst j; exact ⟨_,inf_le_right⟩
    obtain ⟨c,d⟩ := l j (by simpa [e])
    exact ⟨_,inf_le_left.trans d⟩

namespace Facets

variable {p : ∀ i, Facets X (α i)}

def Compatible (p : ∀ i, Facets X (α i)) :=
  ∀ i j a b, ((p i).tab a).Compat ((p j).tab b)

namespace Compatible
variable (h : Compatible p)
include h

lemma cohere (a : ∀ i, α i) : Cohere (fun i => (p i).tab (a i)) :=
  fun _ _ => h ..

def product [Finite ι] : Facets X (∀ i, α i) where
  tab a := (h.cohere a).meet
  apart {a b} n := by
    obtain ⟨i,d⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun e => n (funext e))
    exact iInf_le_of_le i (le_iSup_of_le i ((p i).apart d))
  full := cover_product h (fun i => (p i).full)

lemma holds [Finite ι] {U} (g : ∀ i, (p i).Holds U) : h.product.Holds U :=
  fun _ => (h.cohere _).meet_keeps (fun i => g i _)

end OAI.NumberTheory.Langlands.Shutter.Facets.Compatible
