module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Mesh
public import OAI.NumberTheory.Langlands.DG.Chain.DiskLift
public import OAI.NumberTheory.Langlands.DG.Enh

/-! # Lifting chord atlases -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG

variable {C D : DGCat} (F : Strict C D)

variable {X : I → C.Obj}

namespace Atlas

structure Line (q : Atlas (fun i => F.obj (X i))) (s : Seg) where
  g : C.Z (X s.l) (X s.r)
  eqn : F.zmap g = q.step s

variable {F} {q : Atlas (fun i => F.obj (X i))} {s : Seg}

def Seal (l : Line F q s.L) (r : Line F q s.R) (g : Line F q s) : Prop :=
  ∃ t, Deg (-1) t ∧
    (C.hom _ _).d t = (C.zcomp r.1 l.1).1 - g.1.1 ∧ F.map t = q.rel s

theorem map_pair (l : Line F q s.L) (r : Line F q s.R) :
    F.map (C.zcomp r.1 l.1).1 = (D.zcomp (q.step s.R) (q.step s.L)).1 := by
  rw [← l.2, ← r.2]
  exact F.map_comp ..

theorem small (l : Line F q s.L) (r : Line F q s.R) (g : Line F q s)
    (disk : (@F.map (X s.l) (X s.r)).DiskLift (-1)) : Seal l r g := by
  refine disk _ _ ((C.zcomp r.1 l.1).2.1.sub g.1.2.1) ?_ (q.degree s) ?_
  · rw [map_sub,(C.zcomp r.1 l.1).2.2,g.1.2.2,sub_self]
  · rw [q.key,map_sub,map_pair,← g.2]; rfl


def SurjNeg (F : Strict C D) (X : I → C.Obj) : Prop :=
  ∀ i j y, Deg (-1) y → ∃ x, Deg (-1) x ∧ (@F.map (X i) (X j)) x = y

theorem grow (l : Line F q s.L) (r : Line F q s.R) (surj : SurjNeg F X) :
    ∃ g : Line F q s, Seal l r g := by
  obtain ⟨t,ht,et⟩ := surj _ _ _ (q.degree s)
  let z := C.zcomp r.1 l.1
  let g : C.Z (X s.l) (X s.r) := ⟨z.1 - (C.hom _ _).d t,z.2.1.sub ht.d,by
    change (C.hom _ _).d _ = 0; rw [map_sub,z.2.2,Ch.dd,sub_self]⟩
  have e : F.zmap g = q.step s := Subtype.ext (by
    change F.map ((C.zcomp _ _).1 - _) = _
    rw [map_sub,map_pair,← F.map.d,et,q.key,sub_sub_cancel])
  refine ⟨⟨g,e⟩,t,ht,?_,et⟩
  exact (sub_sub_cancel _ _).symm


variable (F q)

theorem pull (d : Mesh) (surj : SurjNeg F X)
    (tiny : ∀ s, d.near s → Nonempty (Line F q s))
    (disk : ∀ s, d.near s → (@F.map (X s.l) (X s.r)).DiskLift (-1)) :
    ∃ p : Atlas X, (∀ s, F.zmap (p.step s) = q.step s) ∧
      ∀ s, F.map (p.rel s) = q.rel s := by
  obtain ⟨g,-,h⟩ := d.fill (fun s e => Classical.choice (tiny s e))
    (fun _ _ l r => (grow l r surj).choose)
  have sat (s) : Seal (g s.L) (g s.R) (g s) := by
    by_cases k : d.near s
    · exact small _ _ _ (disk s k)
    · rw [h s k]
      exact (grow _ _ surj).choose_spec
  choose t ht et mt using sat
  exact ⟨⟨fun s => (g s).1,t,ht,et⟩,fun s => (g s).2,mt⟩

open DG.Shape

theorem key_eq (p : Atlas X)
    (h : ∀ s, F.zmap (p.step s) = q.step s) (e : ∀ s, F.map (p.rel s) = q.rel s) :
    (F.post shape).obj p.diagram = q.diagram := by
  refine Diag.ext rfl (fun {i j} z => heq_of_eq ?_)
  rw [F.post_on]
  refine edge_ext (X := fun i => F.obj (X i)) (Y := fun i => F.obj (X i))
    (fun {_ _} => F.map.val ∘ₗ val p.tau) (val q.tau) ?_ ?_ ?_ z
  · intro i; rw [LinearMap.comp_apply,v_eq,v_eq,map_zero]
  · intro s; rw [LinearMap.comp_apply,u_eq,u_eq,← h]; rfl
  · intro s; rw [LinearMap.comp_apply,w_eq,w_eq,e]


theorem reassemble (y : Diag shape D) : (atlas y).diagram = y := by
  refine Diag.ext rfl (fun z => heq_of_eq ?_)
  exact edge_ext (val (atlas y).tau) (val y.tau)
    (fun i => by rw [v_eq,val_v]) (atlas y).u_eq (atlas y).w_eq z

theorem exists_line (surj : SurjNeg F X) (g : X s.l ⟶ X s.r)
    (h : F.h.map g = D.π (q.step s)) : Nonempty (Line F q s) := by
  obtain ⟨z,rfl⟩ := C.π_surjective g
  rw [F.h_map_π] at h
  obtain ⟨t,ht,dt⟩ := D.π_eq_iff.mp h
  obtain ⟨w,hw,rfl⟩ := surj _ _ _ ht
  let a : C.Z (X s.l) (X s.r) := ⟨z.1 - (C.hom _ _).d w,z.2.1.sub hw.d,by
    change (C.hom _ _).d _ = 0; rw [map_sub,z.2.2,Ch.dd,sub_self]⟩
  refine ⟨a,Subtype.ext ?_⟩
  change F.map (z.1 - _) = _
  rw [map_sub,← F.map.d,dt]
  exact sub_sub_cancel ..

theorem lift (d : Mesh) (surj : SurjNeg F X)
    (tiny : ∀ s, d.near s → ∃ g, F.h.map g = D.π (q.step s))
    (disk : ∀ s, d.near s → (@F.map (X s.l) (X s.r)).DiskLift (-1)) :
    ∃ p : Atlas X, (F.post shape).obj p.diagram = q.diagram := by
  obtain ⟨p,h,e⟩ := pull F q d surj (fun s k =>
    (tiny s k).elim fun _ v => exists_line F q surj _ v) disk
  exact ⟨p,key_eq F q p h e⟩


end Atlas
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
