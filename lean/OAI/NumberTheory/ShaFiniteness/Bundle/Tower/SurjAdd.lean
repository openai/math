module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Dense
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Interval

/-!
# Surjectivity for addition

If two subobjects generate on a lattice modulo depth one, then they generate exactly.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Tower.Sub
open Stage.Obj
variable {H : Stage} {M : H.Motion} {T : Tower M}

theorem sg_eq_sup (R : T.Lat) {X Y Z : T.Sub} (ha : X ≤ Z) (hb : Y ≤ Z)
    (h : Z.cut R (R.down 1) ≤ X.cut R (R.down 1) ⊔ Y.cut R (R.down 1)) :
    R.sg ⊓ Z.sg = R.sg ⊓ X.sg ⊔ R.sg ⊓ Y.sg := by
  let f : X.sub ×ₜ Y.sub ⟶ₜ Z.sub :=
    (X.incl.comp (Tower.fst ..) + Y.incl.comp (Tower.snd ..)).restrict Z fun p =>
      Z.sg.add_mem (ha p.1.property) (hb p.2.property)
  let L := (X.subLat R).prod (Y.subLat R)
  have hf : f.Sends L (Z.subLat R) :=
    fun _ hp => R.add_mem hp.1 hp.2
  have g : f.Onto L (Z.subLat R) := by
    refine hf.onto fun z hz => ?_
    obtain ⟨_,hx,_,hy,e⟩ := Cut.mem_sup.mp (h (mem_cut.mpr ⟨⟨z.val,hz⟩,z.property,rfl⟩))
    obtain ⟨x,kx,rfl⟩ := mem_cut.mp hx
    obtain ⟨y,ky,rfl⟩ := mem_cut.mp hy
    refine ⟨(⟨_,kx⟩,⟨_,ky⟩), ⟨x.property,y.property⟩,?_⟩
    rw [← subLat_down]
    rw [← map_add] at e
    exact (R.cls_eq_cls ..).mp e.symm
  refine le_antisymm ?_ (sup_le (inf_le_inf le_rfl ha) (inf_le_inf le_rfl hb))
  intro z hz
  obtain ⟨⟨x,y⟩,hp,e⟩ := g.lift ⟨z,hz.2⟩ hz.1
  exact AddSubgroup.mem_sup.mpr
    ⟨_,⟨hp.1,x.property⟩, _,⟨hp.2,y.property⟩,congrArg Z.incl e⟩

end OAI.NumberTheory.ShaFiniteness.Tower.Sub
