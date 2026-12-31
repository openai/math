module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Gap test on a single arrow
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Cube
open scoped Ac

namespace Eddy

lemma edge : Edge (⊥ : Vtx 1) ⊤ :=
  ⟨bot_le, by simp [codim]⟩

private local instance (k : ℕ) : Subsingleton (Layer 1 k) :=
  ⟨fun ⟨v,h⟩ ⟨w,h'⟩ => Subtype.ext (by
    have e := h.trans h'.symm
    funext i
    obtain rfl : i = 0 := Subsingleton.elim ..
    simp only [level, Fin.sum_univ_one] at e
    change v 0 = w 0
    revert e; cases v 0 <;> cases w 0 <;> simp)⟩

private abbrev b : Layer 1 0 := ⟨⊥, by simp [level]⟩
private abbrev t : Layer 1 1 := ⟨⊤, by simp [level]⟩

variable {C : Ac} [Abel C] {X : Vtx 1 → C} {f : ∀ v w, Edge v w → Mor (X v) (X w)}

omit [Abel C] in
private lemma vanishes (k : ℕ) : IsZeroA (bipro (fun s : Layer 1 (k+2) => X s.1)) := by
  have : IsEmpty (Layer 1 (k+2)) := ⟨by rintro ⟨v,h⟩; have := level_add_codim v; omega⟩
  exact bipro.isZero_of_empty _

private lemma first : NoGap X f ↔ (diff X f 0).IsIso := by
  have d := (vanishes 0).eq_to (diff X f 1)
  rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.epic_iff_range]
  constructor
  · intro h
    simpa [demand, supply, layerCut, d] using And.intro (h 0) (h 1)
  · rintro ⟨k,r⟩ (_|_|i)
    · simp [demand, supply, layerCut, k]
    · simp [demand, supply, layerCut, r]
    · intro x _
      rw [(vanishes i).all_eq_zero x]
      exact Sb.zero_mem _

lemma one : NoGap X f ↔ (f _ _ edge).IsIso := by
  let i := bipro.singleton (fun s => X s.1) b
  let j := bipro.singleton (fun s => X s.1) t
  have sg : sign b.1 t.1 = 1 := by
    simp [sign, edge.le, edge.codim, parity]
  have e : i.inv ≫ₐ diff X f 0 ≫ₐ j.hom = f _ _ edge := by
    change bipro.entry (diff X f 0) t b = _
    rw [entry_diff, inc_edge (show Edge b.1 t.1 from edge), sg, one_smul]
  rw [first, ← e]
  exact ⟨fun h => i.inv_isIso.seq (h.seq j.hom_isIso),
    fun h => (h.of_seq_right i.inv_isIso).of_seq_left j.hom_isIso⟩

lemma exact_iff {I D : Type} {M : Machine I} {r : Reader M D} {B : Board M D 1} :
    r.Exact B ↔ (r.map (B.obj ⊥) (B.obj ⊤) (B.map bot_le)).IsIso :=
  one

end Eddy
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
