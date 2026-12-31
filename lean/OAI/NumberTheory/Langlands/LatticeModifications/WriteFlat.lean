module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Gear
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# On flat weaves, multiplication along ordinary pages is literal

Derive the comparison at the problem column using validity there;
the ordinary coord maps are unit insertions by flatness, allowing
cancellation. Recover the units by uniqueness.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply Dust
open scoped Ac
variable {N : Ac.{0}} [Tensor N]

namespace WriteFlat

open CategoryTheory.Langlands

private theorem double {A : N} (u v : Mor (tUnit N) A)
    (m : Mor (A ⊗ₒ A) A)
    (h : u ▷ₐ A ≫ₐ m = (tLUnit A).hom) :
    u ⊗ₐ v ≫ₐ m = (tLUnit _).hom ≫ₐ v := by
  rw [← tLUnit_nat, ← h, ← Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

private theorem unit_unique {A : N} (u v : Mor (tUnit N) A)
    (m : Mor (A ⊗ₒ A) A)
    (h : u ▷ₐ A ≫ₐ m = (tLUnit A).hom)
    (k : A ◁ₐ v ≫ₐ m = (tRUnit A).hom) : u = v := by
  apply (tLUnit _).hom_isIso.cancel_left.mp
  rw [← double u v m h, tLUnit_tUnit, ← tRUnit_nat, ← k,
    ← Mor.seq_assoc, tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid]

public theorem unit_unique' {A B : N} {u : Mor (tUnit N) A} {v : Mor (tUnit N) B}
    {m : Mor (A ⊗ₒ A) A} {n : Mor (B ⊗ₒ B) B} (e : ArrowEq m n)
    (h : u ▷ₐ A ≫ₐ m = (tLUnit A).hom)
    (k : B ◁ₐ v ≫ₐ n = (tRUnit B).hom) : ArrowEq u v := by
  cases e.tgt
  rw [← e.eq] at k
  exact .ofEq (unit_unique _ _ _ h k)

private def addon {D : N} (u : Mor (tUnit N) D) (A : N) :=
  (tRUnit A).inv ≫ₐ A ◁ₐ u

private theorem ins {A B C D : N} (u : Mor (tUnit N) D)
    (m : Mor (A ⊗ₒ B) C) (n : Mor (D ⊗ₒ D) D)
    (h : u ▷ₐ D ≫ₐ n = (tLUnit D).hom) :
    addon u A ⊗ₐ addon u B ≫ₐ (tInterchange ..).hom ≫ₐ m ⊗ₐ n =
      m ≫ₐ addon u C := by
  unfold addon tInterchange
  calc
    _ = (tRUnit _).inv ≫ₐ m ⊗ₐ ((tLUnit _).inv ≫ₐ u ⊗ₐ u ≫ₐ n) := by strings
    _ = _ := by rw [double u u n h]; strings

omit [Tensor N] in
private theorem cancel {A B C A' B' : N} {m : Mor A B} {n : Mor A' B'}
    {i : Mor B C} {j : Mor B' C}
    (e : ArrowEq i j) (z : j.IsIso) (t : ArrowEq (m ≫ₐ i) (n ≫ₐ j)) :
    ArrowEq m n := by
  cases e.src
  cases t.src
  rw [e.eq] at t
  exact .ofEq (z.cancel_right.mp t.eq)

variable {w : Weave N Badge} {F : Badges} (v : w.Valid F) (f : w.Flat F)
include v f

public theorem mult {A B C : Badges} (j : CatWords A B C) (s : C ⊆ F) :
    ArrowEq (w.mult ⟨A,∅⟩ ⟨B,∅⟩ ⟨C,∅⟩) (w.b.mul A B C) := by
  let c : Cell Badge := ⟨C,∅⟩
  have p : c.Fits F := ⟨s,Finset.empty_subset _,by simp [c]⟩
  have x : Join ⟨A,∅⟩ ⟨B,∅⟩ c := ⟨j,by constructor <;> simp [c]⟩
  apply cancel (f C s (Bits.top _))
  · exact (tRUnit _).inv_isIso.seq ((IsoA.refl _).tensor v.rotor.strong.unit_iso.iso).hom_isIso
  · rw [v.compat x p]
    change ArrowEq _ (_ ≫ₐ addon _ _)
    rw [← ins _ _ _ (v.rotor.strong.lunit (Finset.empty_subset _))]
    exact ((f _ (j.left.trans s) _).tensor (f _ (j.right.trans s) _)).seq .rfl

end WriteFlat

end OAI.NumberTheory.Langlands.LatticeModifications
