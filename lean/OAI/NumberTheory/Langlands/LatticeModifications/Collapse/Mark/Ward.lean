module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkPrice
public import OAI.NumberTheory.Langlands.DG.DGShrink
public import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # The ward of a mark -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory Limits DG

variable {C : DGCat.{0}} [Stable C] (m : Mark C)

/-- Object property: the relief arrow is an isomorphism. -/
def Ward (x : C.Obj) : Prop := IsIso (m.arrow x)

theorem Ward.shift {m : Mark C} {x} (s : m.Ward x) (n) :
    m.Ward ((C.shiftF n).obj x) := by
  have : IsIso (atV m.s x) := s
  suffices IsIso (atV m.s ((C.shiftF n).obj x)) by exact this
  suffices IsIso (atV m.s ((C.shiftF n).obj x) ≫ m.T.shiftMap n x) from
    IsIso.of_isIso_comp_right _ (m.T.shiftMap n x)
  rw [DGCat.Obj.shift_trans]
  infer_instance

theorem ward_cone {x y z} {f : x ⟶ y} {g : y ⟶ z}
    (t : C.triCat.tri f g) (p : m.Ward x) (q : m.Ward y) : m.Ward z := by
  obtain ⟨h,u⟩ := DGCat.Tri.full t
  have : IsIso (m.arrow x) := p
  have : IsIso (m.arrow y) := q
  have : IsIso (m.arrow (C.S.obj x)) := p.shift 1
  have : IsIso (m.arrow (C.S.obj y)) := q.shift 1
  let k := -C.S.map f
  have v : C.triCat.tri g h := u.rotate.tri
  have w : C.triCat.tri h k := u.rotate.rotate.tri
  have surj (a) (i : a ⟶ m.obj z) : ∃ b, b ≫ m.arrow z = i := by
    let l := i ≫ m.h.map h ≫ inv (m.arrow _)
    have il : l ≫ m.arrow _ = i ≫ m.h.map h := by simp [l]
    have lk : l ≫ k = 0 := by
      rw [← cancel_mono (m.arrow _), zero_comp, Category.assoc, m.naturality,
        ← Category.assoc, il, Category.assoc,(m.exact w).comp,comp_zero]
    obtain ⟨b,r⟩ := w.lift lk
    have sub : (i - b ≫ m.arrow z) ≫ m.h.map h = 0 := by
      rw [Preadditive.sub_comp,Category.assoc,← m.naturality,← Category.assoc,r,il,sub_self]
    obtain ⟨c,f⟩ := (m.exact v).lift sub
    exact ⟨b + c ≫ inv (m.arrow y) ≫ g, by
      rw [Preadditive.add_comp,Category.assoc,Category.assoc,m.naturality g,
        IsIso.inv_hom_id_assoc,f,add_sub_cancel]⟩
  obtain ⟨b,r⟩ := surj _ (𝟙 _)
  refine ⟨b,?_,r⟩
  let d := m.arrow z ≫ b - 𝟙 z
  suffices d = 0 from sub_eq_zero.mp this
  have i : d ≫ m.arrow z = 0 := by
    unfold d; rw [Preadditive.sub_comp,Category.assoc,r,Category.comp_id,Category.id_comp,sub_self]
  have j : d ≫ h = 0 := by
    rw [← cancel_mono (m.arrow _), zero_comp, Category.assoc,m.naturality,
      ← Category.assoc,i,zero_comp]
  obtain ⟨c,s⟩ := v.lift j
  rw [← s, Category.assoc,m.naturality,← Category.assoc] at i
  obtain ⟨a,l⟩ := (m.exact t).lift i
  have e : (a ≫ inv (m.arrow x)) ≫ f = c := by
    rw [← cancel_mono (m.arrow y),Category.assoc,m.naturality,Category.assoc,
        IsIso.inv_hom_id_assoc,l]
  rw [← s, ← e, Category.assoc,t.comp,comp_zero]

instance : Stable (C.full m.Ward) := by
  apply C.stable_reindex
  · obtain ⟨x,e⟩ := Stable.zero (C:=C)
    have z : IsZero x := by
      rw [IsZero.iff_id_eq_zero]
      change C.π _ = _
      exact (congrArg C.π (Subtype.ext e)).trans (map_zero _)
    exact ⟨⟨x,z.isIso (m.h.map_isZero z) _⟩,e⟩
  · intro x n
    exact ⟨⟨_,x.property.shift n⟩,rfl⟩
  · intro x y f
    exact ⟨⟨_, m.ward_cone (C.cone f).fullTri.tri x.property y.property⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
