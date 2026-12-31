module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cable
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Mixer

/-!
# Cut along a cable, and mixer seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {D : Ac.{0}} [Abel D] {I : Type} [Fintype I]
variable {x y : D}

namespace Cable

variable {X Y : I → D} (a : Cable X x) (b : Cable Y y)

def cut (U : ∀ i, Sb (X i)) : Sb x :=
  a.frame.hom.push (Sb.prodPi U)

theorem cut_le {U : ∀ i, Sb (X i)} {T : Sb x} :
    a.cut U ≤ T ↔ ∀ i, (a.incl i).push (U i) ≤ T := by
  rw [cut, Mor.push_le_iff, Sb.prodPi_le_iff]
  simp only [Mor.push_le_iff, ← Mor.seq_pull, frame_incl]

theorem le_cut {U : ∀ i, Sb (X i)} {T : Sb x} :
    T ≤ a.cut U ↔ ∀ i, (a.proj i).push T ≤ U i := by
  rw [← a.frame.hom_epic.push_pull T]
  rw [cut, Mor.push_le_iff, a.frame.hom_monic.pull_push, Sb.le_prodPi_iff]
  simp only [← Mor.seq_push, frame_proj]

theorem cut_eq {U : ∀ i, Sb (X i)} {T : Sb x} :
    a.cut U = T ↔ (∀ i, (a.incl i).push (U i) ≤ T) ∧ (∀ i, (a.proj i).push T ≤ U i) := by
  rw [le_antisymm_iff, cut_le, le_cut]

theorem incl_push (U) (i) : (a.incl i).push (U i) ≤ a.cut U := a.cut_le.mp le_rfl i

theorem proj_push (U) (i) : (a.proj i).push (a.cut U) = U i := by
  rw [cut, ← Mor.seq_push, frame_proj, Sb.push_proj_prodPi]

theorem push_cut_le {U : ∀ i, Sb (X i)} {T : Sb y} {f : Mor x y} :
    f.push (a.cut U) ≤ T ↔ ∀ i, (a.incl i ≫ₐ f).push (U i) ≤ T := by
  rw [Mor.push_le_iff, cut_le]
  simp only [Mor.seq_push, Mor.push_le_iff]

theorem push_le_cut {U : ∀ i, Sb (X i)} {T : Sb y} {f : Mor y x} :
    f.push T ≤ a.cut U ↔ ∀ i, (f ≫ₐ a.proj i).push T ≤ U i := by
  rw [le_cut]; simp only [Mor.seq_push]

theorem sends {U : ∀ i, Sb (X i)} {V : ∀ i, Sb (Y i)} {f : Mor x y} :
    f.push (a.cut U) ≤ b.cut V ↔
      ∀ i j, (a.incl i ≫ₐ f ≫ₐ b.proj j).push (U i) ≤ V j := by
  rw [push_cut_le]
  simp only [push_le_cut, Mor.seq_assoc]

@[simp] theorem cut_bp (U : ∀ i, Sb (X i)) : (bp X).cut U = Sb.prodPi U := by
  rw [cut_eq]
  exact ⟨fun i => Mor.push_le_iff.mpr (Sb.pull_incl_prodPi U i).ge,
    fun i => (Sb.push_proj_prodPi U i).le⟩

end Cable

namespace Mixer

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] {X Y : ∀ i, C i}
variable (w : Mixer C D)
variable (a : Cable (fun i => w.lane i (X i)) x) (b : Cable (fun i => w.lane i (Y i)) y)

def weave : w.fuse.Seam X x := ⟨a.frame⟩

theorem weave_arrow (f : ∀ i, Mor (X i) (Y i)) (g : Mor x y) :
    (w.weave a).Arrow (w.weave b) f g ↔
      ∀ i, a.incl i ≫ₐ g = (w.lane i).map (f i) ≫ₐ b.incl i :=
  a.arrow_iff b (fun _ => _) g

theorem weave_cut (U : ∀ i, Sb (X i)) :
    (w.weave a).cut U = a.cut (fun i => (w.lane i).sub (U i)) := by
  rw [Fuse.Seam.cut, w.cut]
  rfl

end Mixer

variable {X : I → D}

@[instance_reducible]
def Cable.seam (a : Cable X x) : (Mixer.id I D).fuse.Seam X x :=
  (Mixer.id I D).weave a

theorem Cable.seam_cut (a : Cable X x) (U : ∀ i, Sb (X i)) :
    a.seam.cut U = a.cut U := by
  rw [Cable.seam, Mixer.weave_cut]
  change a.cut (fun i => (AF.id D).sub (U i)) = _
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
