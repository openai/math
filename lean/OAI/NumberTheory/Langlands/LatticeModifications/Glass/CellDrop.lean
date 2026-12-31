module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel

/-!
# Drop charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands


open Depths
open scoped Ac
set_option autoImplicit false

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

variable {X Y : C} {x a : Sb X}

def drop (x a : Sb X) := rate (a.proj.push x)

lemma drop_push {b : Sb Y} (f : Mor X Y) (ha : f.push a ≤ b) :
    drop (f.push x) b ≤ drop x a := by
  have h : a ≤ (f ≫ₐ b.proj).ker := by simpa [Mor.ker_seq] using Mor.push_le_iff.mp ha
  unfold drop
  rw [← Mor.seq_push, ← a.proj_desc _ h, Mor.seq_push]
  exact rate_push ..

lemma drop_anti {b : Sb X} (h : a ≤ b) : drop x b ≤ drop x a := by
  simpa using drop_push (x := x) (a := a) (b := b) (aid X) (by simpa)

lemma drop_free (x : Sb X) : drop x ⊥ = rate x := by
  apply le_antisymm (rate_push ..)
  let a : Sb X := ⊥
  change _ ≤ rate (a.proj.push x)
  simpa [← Mor.seq_push] using rate_push (a.desc (aid X) bot_le) (a.proj.push x)

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)] {A B D : FB C} {W h : ℝ}

lemma drop_enamel (hw : 0 ≤ W) (e : IsoA (A ⊗ₒ B) D)
    {x a : Sb (win W A)} {y b : Sb (win W B)} {z : Sb (win W D)}
    (hx : Killed h x.obj) (hy : Killed h y.obj) (ha : a ≤ x) (hb : b ≤ y)
    (hz : enamel e h a y ≤ z) (hz' : enamel e h x b ≤ z) :
    drop (enamel e h x y) z ≤ drop x a * drop y b := by
  obtain ⟨i, e₁, _⟩ := facet_iso hw A B
  let f := i ≫ₐ (win W).map e.hom
  have eq (a b) : enamel e h a b = f.push (diamond h a b) := by
    unfold enamel f
    rw [← push_facet hw, Mor.seq_push, ← Mor.seq_push (winComp ..), e₁, Mor.aid_push]
  rw [eq] at hz hz' ⊢
  refine (drop_push (a := f.pull z) f (Mor.push_le_iff.mpr le_rfl)).trans ?_
  exact diamond_profile_cell hx hy ha hb (Mor.push_le_iff.mp hz) (Mor.push_le_iff.mp hz') 0

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
