module

public import OAI.NumberTheory.Langlands.DG.Chain.DiskLift
public import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Site.SealBasic
public import OAI.NumberTheory.Langlands.DG.ShapeCat
import OAI.NumberTheory.Langlands.LatticeModifications.SealCell.Task.Reply

/-! # Transfinite cochain lifting through built maps -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.SealCell

open CategoryTheory DG

variable {C : DGCat.{0}} {K L : Shape} {n : ℤ}

abbrev disk (k : K ⟶ L) (F G : Diag L C) (n : ℤ) : Prop :=
  ((k.pull C).map (X := F) (Y := G)).DiskLift n

open Cable

private lemma of_disk {k : K ⟶ L} {t : Task C L n}
    (h : disk k t.a.x t.a.y n) : Task.Fills k t := by
  rcases t with ⟨⟨F,G,x⟩,zx,dx⟩
  rintro ⟨u,v,y⟩ ⟨dy,e⟩
  obtain rfl : u = (k.pull C).obj F := congrArg Cable.x e
  obtain rfl : v = (k.pull C).obj G := congrArg Cable.y e
  obtain ⟨z,dz,ez,pz⟩ := h x y dx zx dy (Cable.val_inj e.symm)
  exact ⟨⟨F,G,z⟩,⟨dz,Cable.ext rfl rfl (heq_of_eq ez)⟩, Cable.ext rfl rfl (heq_of_eq pz)⟩


/-- To solve a disk-lifting problem on the cochain restriction along a built
map, it suffices to have the same property (same degree) locally. -/
theorem Site.Built.disk_lift {T : Shape} {s : Site T} {k : K ⟶ L} {z : L ⟶ T}
    (hb : s.Built k z) (F G : Diag L C)
    (hf : ∀ ⦃A B⦄ (f : A ⟶ B), s.free f → ∀ (u : B ⟶ L),
      disk f ((u.pull C).obj F) ((u.pull C).obj G) n)
    (hl : ∀ i (u : s.B i ⟶ L), s.ok i (u ≫ z) →
      disk (s.tile i) ((u.pull C).obj F) ((u.pull C).obj G) n) :
    disk k F G n := by
  intro x y dx zx dy e
  let t : Task C L n := ⟨⟨F,G,x⟩,zx,dx⟩
  have h := t.built_fills hb (fun _ _ f h b => of_disk (hf f h b))
    (fun i u h => of_disk (hl i u h))
  obtain ⟨⟨u,v,w⟩,⟨dw,ew⟩,pw⟩ := h ⟨_,_,y⟩ ⟨dy, Cable.ext rfl rfl (heq_of_eq e.symm)⟩
  have e1 := congrArg Cable.x ew
  have e2 := congrArg Cable.y ew
  change u = F at e1
  change v = G at e2
  subst u v
  exact ⟨w,dw,Cable.val_inj ew,Cable.val_inj pw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.SealCell
