module
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Binder
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Muffs
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Permit

/-! # Comparing at an overlap -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Eaves
open _root_.CategoryTheory DG Pair.Illum Emission Supply PIT Licence FullTest

set_option backward.isDefEq.lazyProjDelta false

section
variable {ι : Type} {S T S' : Test ι} {l : Rail S T} {r : Rail S S'}
    {C D : DGCat.{0}} {F : C ⟶ T.Rep D} {G : C ⟶ S'.Rep D}

private theorem square (b : Rail.Link l r F G) {p q : S.Packet} (f : p ⟶ q) (X : C.Obj)
    {g : l.f.obj p ⟶ l.f.obj q} {h : r.f.obj p ⟶ r.f.obj q}
    (i : l.f.map f = g) (j : r.f.map f = h) :
    ((F.h ⋙ T.observe D).obj X).map g ≫ (b.slice q).hom.app X =
      (b.slice p).hom.app X ≫ ((G.h ⋙ S'.observe D).obj X).map h := by
  rw [← i,← j]
  exact (b.fieldIso.hom.app X).naturality f

end

section
variable {D : Type} [Category* D]
variable {a b c a' b' c' : D}

private theorem sync (i : a ≅ c) (j : b ≅ c) (i' : a' ≅ c') (j' : b' ≅ c')
    {f : a ⟶ a'} {f' : b ⟶ b'} {g : c ⟶ c'}
    (h : f ≫ i'.hom = i.hom ≫ g) (k : f' ≫ j'.hom = j.hom ≫ g) :
    f ≫ i'.hom ≫ j'.inv = (i.hom ≫ j.inv) ≫ f' := by
  rw [← cancel_mono j'.hom]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,h,k,j.inv_hom_id_assoc]

private theorem pin_diag {H : Type} [Category* H] (F : H ⥤ D) (x : H)
    (i : a ≅ c) (j : b ≅ c)
    {f : a ⟶ F.obj x} {f' : b ⟶ F.obj x} {g : c ⟶ F.obj x}
    (h : i.hom ≫ g = f ≫ F.map (𝟙 x)) (k : j.hom ≫ g = f' ≫ F.map (𝟙 x)) :
    (i.hom ≫ j.inv) ≫ f' = f := by
  rw [F.map_id, Category.comp_id] at h k
  rw [Category.assoc, ← k, j.inv_hom_id_assoc, h]

end

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}

private abbrev mini (p : Joint P π) : (miniProgram P).Packet :=
  ⟨p.sheet,(Edict.mini.ok ..).mpr p.domestic⟩

theorem permits (h : Crossing P π) : Permits P π where
  allows _ o := (h.shared o).mpr
  go {_ q} _ := h.go q.domestic
  inverted {p q} _ := h.inverts p.domestic q.domestic p.official q.official

variable [RoofLaw] [Gear.Gels]

theorem compare (h : Crossing P π) (muffs : P.Muffs s)
    (a : (stock P π).Arsenal s) (b : (stock P free).Arsenal s)
    (fuel : Fuel (P.F.degrees s) (miniProgram P).test)
    {Y : Mint P.heart} (y : Y.Good 1) {m : Seal.Mode} {e : P.Extension}
    (cert : e.Certified) {z : P.Sibling m e}
    (x : P.bill.studio.Sightline P.F.cone m Y) (w : P.Monitor s Y π z)
    (t : P.Monitor s Y free z) : Nonempty (Alignment x w) := by
  obtain ⟨i,gi,pi⟩ := muffs.native b fuel
    h.left_car.rail h.right_car.rail h.miniMatch cert y x t
  obtain ⟨j,gj,pj⟩ := muffs.official a b (muffs.fuel a)
    (Rail.id _) h.up_car.rail h.upMatch cert y w t
  refine ⟨⟨fun p => i.slice (mini p) ≪≫ (j.slice p.right).symm, ?_, ?_, ?_⟩⟩
  · exact fun p => (gi (mini p)).trans (gj p.right).symm
  · intro p k s
    have e := pin_diag Y.up _ ((i.slice (mini p)).app (P.earned m k))
      ((j.slice p.right).app _) (pi k (mini p) s) (pj k p.right s)
    exact e
  · intro p q f g X
    have l : (miniProgram P).Go false p.sheet q.sheet f := Edict.mini.enter _ g
    have I := square i ((miniProgram P).arrow (mini p) (mini q) f) X
      (h.left.send_arrow l) (h.right.send_arrow l)
    have J := square j (right f) X rfl (h.up.send_arrow (h.go q.domestic g))
    have e := sync ((i.slice (mini p)).app X) ((j.slice p.right).app X)
      ((i.slice (mini q)).app X) ((j.slice q.right).app X) I J
    exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Eaves
