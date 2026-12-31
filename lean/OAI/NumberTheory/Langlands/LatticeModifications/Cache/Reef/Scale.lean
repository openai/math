module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
public import OAI.NumberTheory.Langlands.BUP.Moor

/-!
# Minting across a sample

Choose row mints and a mint of their step. Expose the pile identifications
as Moors, for the sparse comparisons: each clasp gives a Moor. Its dry
value is the flat vertex (minted using the heart comparison and pile);
its wet values are row mintings of representatives from that clasp.
Each compatible arrow can be hauled.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG Filter

set_option autoImplicit false

open scoped Ac
variable [Serre.Available.{0}]
variable {L : Type} (W : UFrame L) (H : L → Heart)

structure Scale where
  row (i : L) : Mint (H i)
  good (i) : (row i).Good 1
  pile : Mint.Pile W row
  piled : pile.mint.Good 1
  r : pile.Record

namespace Scale

theorem exists_scale [MintLaw] [PileLaw] [W.CI] : Nonempty (Scale W H) := by
  let y i := (H i).mint
  have g i : (y i).Good 1 := (H i).master.toGood
  obtain ⟨p,h⟩ := PileLaw.pile W y g
  exact ⟨y,g,p,h.good,h.record.some⟩

variable {W H} (s : Scale W H) {G : Heart} (E : AF G.C (Heart.step W H).C)

abbrev tank := Mint.pileBup W s.row
abbrev flat := s.pile.mint.pull E

variable {E}
variable {X Y : G.C} {x y : ∀ i, (H i).C}
  (a : Heart.Clasp E X x) (b : Heart.Clasp E Y y)

def hinge : E X ≅ a.obj :=
  ⟨a.iso.hom,a.iso.inv,a.iso.hom_inv,a.iso.inv_hom⟩

-- through nested Step projections
set_option backward.isDefEq.lazyProjDelta false

def moor : s.tank.Moor (fun _ => True)
    (fun i _ => (s.row i).up.obj (x i)) ((s.flat E).up.obj X) where
  large := .of_forall fun _ => trivial
  keel := ⟨_,s.r.bulk a.obj⟩
  wet _ _ := .refl _
  dry := (s.pile.mint.up.mapIso (hinge a) ≪≫ s.r.iso a.obj).symm

omit [Serre.Available] in
private theorem sq {A D : Type} [SmallCategory A] [SmallCategory D] (F : A ⥤ D)
    {x y x' y' : A} {f : x ⟶ y} {g : x' ⟶ y'} {i : x ≅ x'} {j : y ≅ y'}
    {u v : D} {k : F.obj x' ≅ u} {l : F.obj y' ≅ v} {r : u ⟶ v}
    (p : f ≫ j.hom = i.hom ≫ g) (q : F.map g ≫ l.hom = k.hom ≫ r) :
    r ≫ (F.mapIso j ≪≫ l).inv = (F.mapIso i ≪≫ k).inv ≫ F.map f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [← Functor.map_comp, p, Functor.map_comp, Category.assoc, Category.assoc, q]

variable (f : X ⟶ Y) (g : ∀ i, x i ⟶ y i)

theorem haul (h : a.Rel b f g) :
    ∃ t : (s.moor a).Haul (s.moor b) ((s.flat E).up.map f),
      ∀ i, t.sees i trivial trivial = (s.row i).up.map (g i) := by
  refine ⟨⟨s.tank.hom (fun i => (s.row i).up.map (g i)),?_⟩,?_⟩
  · exact sq (f := E.map f) (i := hinge a) (j := hinge b)
      (g := a.map b g) s.pile.mint.up ((Heart.Clasp.rel_iff ..).mp h) (s.r.map a.obj b.obj g)
  · intro i
    erw [BUP.Moor.Haul.sees, BUP.eval_hom]
    exact (Category.id_comp _).trans (Category.comp_id _)

end Scale
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
