module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bout
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Snap

/-!
# Commands on cuts represented strongly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections.Packet
variable {t : Terrain} {d : Desk t} {A : Zone t}

/-- A sway, recorded by the corresponding full cuts. -/
def Glides (g : Command d.F) (A : Zone t) (x y : d.F.Single) : Prop :=
  ∃ u v, d.sf u = x ∧ d.sf v = y ∧ Sways g A u v

namespace Glides

variable {g h : Command d.F} {x y z w : d.F.Single}

lemma sways {u v : d.S.Single} (a : Glides g A (d.sf u) (d.sf v)) : Sways g A u v := by
  obtain ⟨_,_,e,f,s⟩ := a
  rwa [← d.sf.injective e, ← d.sf.injective f]

lemma id (s : Strong d x) : Glides .id A x x :=
  let ⟨_,e⟩ := s; ⟨_,_,e,e,Sways.id⟩

lemma symm (a : Glides g A x y) : Glides g.symm A y x :=
  let ⟨_,_,e,f,s⟩ := a; ⟨_,_,f,e,s.symm⟩

lemma trans (a : Glides g A x y) (b : Glides h A y z) :
    Glides (g.trans h) A x z := by
  obtain ⟨u,v,rfl,rfl,s⟩ := a
  obtain ⟨_,w,e,rfl,t⟩ := b
  cases d.sf.injective e
  exact ⟨_,_,rfl,rfl,s.trans t⟩

lemma top : Glides (d:=d) g A ⊤ ⊤ :=
  ⟨_,_,d.sf.app_top,d.sf.app_top,Sways.top⟩

lemma inf (a : Glides g A x y) (b : Glides g A z w) :
    Glides g A (x ⊓ z) (y ⊓ w) := by
  obtain ⟨_,_,rfl,rfl,s⟩ := a
  obtain ⟨_,_,rfl,rfl,t⟩ := b
  exact ⟨_,_,d.sf.app_inf ..,d.sf.app_inf ..,s.inf t⟩

lemma iInf {ι : Sort*} [Finite ι] {x y : ι → d.F.Single}
    (a : ∀ i, Glides g A (x i) (y i)) : Glides g A (⨅ i, x i) (⨅ i, y i) := by
  classical
  let := Fintype.ofFinite (PLift ι)
  suffices h : ∀ s : Finset (PLift ι),
      Glides g A (s.inf (x <| ·.down)) (s.inf (y <| ·.down)) by
    have eq (f : ι → d.F.Single) : (⨅ i : PLift ι, f i.down) = ⨅ j, f j :=
      le_antisymm (le_iInf fun j => iInf_le (fun i : PLift ι => f i.down) ⟨j⟩)
        (le_iInf fun _ => iInf_le _ _)
    simpa [Finset.inf_eq_iInf,eq] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (top (d:=d) (g:=g) (A:=A))
  | insert i s _ ih =>
    rw [Finset.inf_insert,Finset.inf_insert]
    exact (a _).inf ih

lemma horiz_fixed (hx : d.Horiz x) (hf : ∀ n, g.run n x = x) : Glides g A x x := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨d.hs u,d.hs u,rfl,rfl,Sways.exact_eq fun n b => ?_⟩
  rw [Bout.zone,b.hor,map_inf,g.central _ _ _ b.central,g.run_as,hf]

end Glides

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
