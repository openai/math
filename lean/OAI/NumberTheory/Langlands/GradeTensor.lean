module

public import OAI.NumberTheory.Langlands.Grading.GradeLex
public import OAI.NumberTheory.Langlands.AF.AFDefs
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.AF.AFTransport
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Tensor grading

In an abelian category with biexact tensor, gradings `G`, `H` have
`G.tensor H`, a lexicographic grading. This has associated graded
the tensor of the associated gradeds, including for subobjects.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}

section

variable {D : Ac} [Abel D] {F G : AF C D}

/-- Monic spectator change; extra multiple values appear. -/
private theorem enlarge (e : F.Exact) (d : G.Exact)
    (α : AT F G) (m : ∀ X, (α.app X).Monic) (R : RelA X Y) (A : Sb X) :
    (G.relMap R).push ((α.app X).push (F.sub A)) =
      (α.app Y).push (F.sub (R.push A)) ⊔ G.sub R.mulVal := by
  have dom : (α.app X).pull (G.relMap R).dom = (F.relMap R).dom := by
    rw [← d.sub_rel_dom, ← e.sub_rel_dom,
      d.sub_eq_ker_proj, e.sub_eq_ker_proj, ← Mor.ker_seq, ← α.natural, (m _).ker_seq]
  rw [d.sub_rel_mulVal, e.sub_rel_push]
  apply le_antisymm
  · rintro y ⟨_, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨z, hz⟩ := dom.le (show x ∈ (α.app X).pull (G.relMap R).dom from ⟨_, hy⟩)
    exact ⟨_, ⟨z, ⟨x, hx, hz⟩, rfl⟩, _,
      (G.relMap R).sub_mem_mulVal hy (α.relMap_maps R hz), add_sub_cancel _ _⟩
  · refine sup_le ?_ (RelA.mulVal_le_push ..)
    rintro _ ⟨y, ⟨x, hx, hy⟩, rfl⟩
    exact ⟨_, ⟨_, hx, rfl⟩, α.relMap_maps R hy⟩

end

variable [SemTensor C]

private def natLeft (f : Mor X Y) : AT (tLeft X) (tLeft Y) where
  app W := f ▷ₐ W
  natural g := (wl_seq_wr f g).trans (wr_seq_wl f g).symm

private def natRight (f : Mor X Y) : AT (tRight X) (tRight Y) where
  app W := W ◁ₐ f
  natural g := (wr_seq_wl g f).trans (wl_seq_wr g f).symm

variable [TensorExact C]

namespace RelA

theorem push_right_tensor (R : RelA X Y) (A : Sb X) (B : Sb Z) :
    ((tRight Z).relMap R).push (A.tensor B) =
      (R.push A).tensor B ⊔ R.mulVal.tensor (⊤ : Sb Z) := by
  rw [Sb.tensor_eq_push_right, Sb.tensor_eq_push_right, Sb.tensor_top]
  exact enlarge (tRight_exact _) (tRight_exact _) (natRight B.incl)
    (fun X => (tLeft_exact X).map_monic B.incl_monic) R A

theorem push_left_tensor (R : RelA X Y) (B : Sb Z) (A : Sb X) :
    ((tLeft Z).relMap R).push (B.tensor A) =
      B.tensor (R.push A) ⊔ (⊤ : Sb Z).tensor R.mulVal := by
  rw [Sb.tensor_eq_push_left, Sb.tensor_eq_push_left, Sb.top_tensor]
  exact enlarge (tLeft_exact _) (tLeft_exact _) (natLeft B.incl)
    (fun X => (tRight_exact X).map_monic B.incl_monic) R A

end RelA

namespace Grading

variable [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
variable (G : Grading X Y ι) (H : Grading Z W κ)

-- Use existence to keep the cut definitional without large public imports.
theorem exists_tensor :
    ∃ D : Grading (X ⊗ₒ Z) (Y ⊗ₒ W) (ι ×ₗ κ),
      D.cut = fun p => (tRight Z).relMap (G.cut (ofLex p).1) ≫ᵣ
        (tLeft Y).relMap (H.cut (ofLex p).2) := by
  let G' := (tRight_exact Z).gradingMap G
  let H' := (tLeft_exact Y).gradingMap H
  let T := (tRight W).splitMap G.split
  have block : H'.Blockwise G'.split T :=
    fun j s => (natLeft (G.split.proj s)).relMap_maps (H.cut j)
  exact ⟨G'.lex H' T block, rfl⟩

def tensor : Grading (X ⊗ₒ Z) (Y ⊗ₒ W) (ι ×ₗ κ) where
  split := (G.exists_tensor H).choose.split
  cut p := (tRight Z).relMap (G.cut (ofLex p).1) ≫ᵣ (tLeft Y).relMap (H.cut (ofLex p).2)
  range := by simpa only [(G.exists_tensor H).choose_spec] using (G.exists_tensor H).choose.range
  mulVal := by simpa only [(G.exists_tensor H).choose_spec] using (G.exists_tensor H).choose.mulVal
  ker := by simpa only [(G.exists_tensor H).choose_spec] using (G.exists_tensor H).choose.ker
  total := by simpa only [(G.exists_tensor H).choose_spec] using (G.exists_tensor H).choose.total

theorem tensor_cut (i j) : (G.tensor H).cut (toLex (i, j)) =
    (tRight Z).relMap (G.cut i) ≫ᵣ (tLeft Y).relMap (H.cut j) := rfl

theorem tensor_push (i j) (A : Sb X) (B : Sb Z) :
    ((G.tensor H).cut (toLex (i, j))).push (A.tensor B) =
      ((G.cut i).push A).tensor ((H.cut j).push B) := by
  rw [tensor_cut, RelA.seq_push, RelA.push_right_tensor, mulVal, Sb.bot_tensor, sup_bot_eq,
    RelA.push_left_tensor, mulVal, Sb.tensor_bot, sup_bot_eq]

theorem tensor_block (i j) :
    (G.tensor H).split.block (toLex (i, j)) = (G.split.block i).tensor (H.split.block j) := by
  simpa [range] using G.tensor_push H i j ⊤ ⊤

theorem tensor_dom (i j) :
    ((G.tensor H).cut (toLex (i, j))).dom =
      (G.cut i).dom.tensor (H.cut j).dom ⊔ (G.cut i).ker.tensor (⊤ : Sb Z) := by
  rw [tensor_cut, RelA.dom_seq, ← (tLeft_exact Y).sub_rel_dom,
    ← Sb.top_tensor, RelA.pull, ← AF.relMap_flip, RelA.push_right_tensor]
  simp

theorem tensor_ker (i j) :
    ((G.tensor H).cut (toLex (i, j))).ker =
      (G.cut i).dom.tensor (H.cut j).ker ⊔ (G.cut i).ker.tensor (⊤ : Sb Z) := by
  rw [tensor_cut, RelA.ker_seq, ← (tLeft_exact Y).sub_rel_ker,
    ← Sb.top_tensor, RelA.pull, ← AF.relMap_flip, RelA.push_right_tensor]
  simp

private theorem tensor_span {α β : Type*} (s : Finset α) (t : Finset β)
    (A : α → Sb X) (B : β → Sb Z) (U : Sb (X ⊗ₒ Z))
    (h : ∀ i ∈ s, ∀ j ∈ t, (A i).tensor (B j) ≤ U) :
    (s.sup A).tensor (t.sup B) ≤ U := by
  classical
  have aux (v : Finset β) (C : Sb X) (hv : ∀ j ∈ v, C.tensor (B j) ≤ U) :
      C.tensor (v.sup B) ≤ U := by
    induction v using Finset.induction_on with
    | empty => simp
    | @insert j v _ ih =>
      rw [Finset.sup_insert, Sb.tensor_sup]
      exact sup_le (hv j (by simp)) (ih (fun k hk => hv k (by simp [hk])))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.sup_insert, Sb.sup_tensor]
    exact sup_le (aux _ _ (h i (by simp))) (ih (fun k hk => h k (by simp [hk])))

theorem tensor_grSub (A : Sb X) (B : Sb Z) :
    (G.tensor H).grSub (A.tensor B) = (G.grSub A).tensor (H.grSub B) := by
  apply le_antisymm
  · rw [grSub_le]
    rintro ⟨i, j⟩
    change ((G.tensor H).cut (toLex (i, j))).push _ ≤ _
    rw [tensor_push]
    exact Sb.tensor_mono (G.le_grSub A i) (H.le_grSub B j)
  · refine tensor_span _ _ _ _ _ (fun i _ j _ => ?_)
    rw [← tensor_push]
    exact (G.tensor H).le_grSub _ _

end Grading
end OAI.NumberTheory.Langlands
