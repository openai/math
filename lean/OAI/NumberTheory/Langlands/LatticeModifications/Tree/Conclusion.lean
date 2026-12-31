module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Built
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Generation
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Quotient
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Reading the conclusion as a bijection with factoring families
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree
open CategoryTheory
open scoped Ac

variable {V : Ac.{0}} [Abel V] [Measured V] [LengthComplete V] {M : Type}

theorem generates_iff_span {A B : V} (r : M → Mor A B) :
    Generates r ↔ span r = ⊤ := by
  constructor
  · intro h
    have e : (span r).proj = 0 := by
      apply h.zero
      intro m
      rw [← Mor.range_le_ker_iff, Sb.ker_proj]
      exact le_span r m
    rw [← (span r).ker_proj, e, Mor.ker_zero]
  · intro h
    refine Generates.of_zero ?_
    intro C q g
    rw [← Mor.aid_seq q, ← Mor.range_le_ker_iff]
    apply le_trans (h.symm ▸ (le_top : (aid B).range ≤ ⊤))
    exact span_le fun m => Mor.range_le_ker_iff.mpr (g m)

/-- `trees:quotient`. Given the one-edge inputs at each step (the
`Built` hypothesis), the final tested value has degree zero, the joint
maps generate it (directed join over finite subfamilies), they factor
edgewise, and composition with them is a bijection from maps to any Q
onto exactly the set of families factoring edgewise. -/
theorem treeConclusion {S : Type} {w : S → ℝ}
    {X : Node w V} {l : ℝ} {A E : X.Act} {r : M → (A ⟶ E)}
    {st : ∀ s, l < w s → Stencil (X.val s A) M}
    (b : Built X l r st) (s : S) (hs : l < w s) :
    let row := X.row r s
    let constraints := st s hs
    X.Pure s E ∧ span row = ⊤ ∧ constraints.Respects row ∧
      ∀ Q, Set.BijOn (fun f : Mor (X.val s E) Q => fun m => row m ≫ₐ f)
        Set.univ {u | constraints.Respects u} := by
  obtain ⟨g,p⟩ := treeQuotient b s hs
  refine ⟨g.target, (generates_iff_span _).mp g.generates,
    (p.universal.factors _).mp ⟨aid _,fun m => (Mor.seq_aid _).symm⟩, ?_⟩
  intro Q
  refine ⟨fun f _ => (p.universal.factors _).mp ⟨f,fun _ => rfl⟩,
    fun _ _ _ _ e => g.generates (congrFun e),?_⟩
  intro u hu
  obtain ⟨f,h⟩ := (p.universal.factors u).mpr hu
  exact ⟨f,Set.mem_univ _,(funext h).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tree
