module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.PackTest
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
Nullity of compatible launch whiskers.
-/

open Program

variable {c : Course e} {flat : Prop} {n : ℕ} {X : Board M D n}

lemma zero_rank [RoofLaw] (a : c.Basics flat) (p : e.Packet)
    (z : c.test.rank p = 0) : IsZero (c.test.gen.obj p) := by
  let r := zeroBoard_runs p
  rw [show p = r.cube.obj ⊥ from rfl]
  exact c.test.zero_of_null_cube r.cube
    (c.test.null_of_rel ⟨_,_,r,a.zero (zeroBoard p) z r,rfl⟩) ⊥

lemma null (r : e.program.Runs X) (h : c.declares X) :
    c.test.null (tot r.cube) :=
  c.test.null_of_rel ⟨_,_,_,h,rfl⟩

lemma acted_null (a : c.Stable) (r : e.program.Runs X) (h : c.declares X) {p : e.Packet}
    (d : ∀ v, Compatible p (r.cube.obj v)) :
    c.test.null (tot (acted _ d)) := by
  rw [← r.cube_wl]
  exact null _ (a.wl X _ h r p.ok (r.wl p.ok d))

lemma iso_null {F G : Vtx n ⥤ e.Packet} (u : F ≅ G) (h : c.test.null (tot F)) :
    c.test.null (tot G) :=
  c.test.thick_null.toStable.via_iso ((totFunctor _ _).mapIso u) h

@[instance_reducible]
def whiskIso {p q r : e.Packet} (a : Compatible p q) (b : Compatible p r)
    (u : q ≅ r) : pair a ≅ pair b where
  hom := whisk a b u.hom
  inv := whisk b a u.inv
  hom_inv_id := by rw [← whisk_comp, Iso.hom_inv_id, whisk_id]
  inv_hom_id := by rw [← whisk_comp, Iso.inv_hom_id, whisk_id]

def actedIso {C : Type*} [Category* C] {F G : C ⥤ e.Packet} {p : e.Packet}
    (a : ∀ x, Compatible p (F.obj x)) (b : ∀ x, Compatible p (G.obj x))
    (u : F ≅ G) : acted F a ≅ acted G b :=
  NatIso.ofComponents (fun x => whiskIso (a x) (b x) (u.app x)) fun {x y} f => by
    change whisk (a x) _ (F.map f) ≫ whisk _ _ (u.hom.app y) =
      whisk _ _ (u.hom.app x) ≫ whisk _ (b y) (G.map f)
    rw [← whisk_comp, ← whisk_comp, u.hom.naturality]

variable (b : e.Basic) {l : Launch M D} (h : l.Local e)

include b h

lemma invited : (Course.full e).invites l :=
  (candidate b h).tile

lemma launch_null (k : c.invites l) : c.test.null (tot (launch_runs b h).cube) :=
  iso_null (iso_convoy b h) (null _ k)

lemma launch_compatible {p : e.Packet} {v}
    (d : Compatible p ((launch_runs b h).cube.obj v)) :
    Compatible p ((candidate b h).runs.cube.obj v) := by
  rw [e.compatible] at *
  change apartFrom e.st _ (l.convoy.board.obj v).box.use
  rw [use_convoy]
  exact d

lemma acted_launch_null (a : c.Stable) (k : c.invites l) {p : e.Packet}
    (d : ∀ v, Compatible p ((launch_runs b h).cube.obj v)) :
    c.test.null (tot (acted _ d)) :=
  iso_null (actedIso (fun v => launch_compatible b h (d v)) d (iso_convoy b h))
    (acted_null a _ k _)


end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
