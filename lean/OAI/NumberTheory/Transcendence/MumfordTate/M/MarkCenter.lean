module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShines
public import OAI.NumberTheory.Transcendence.Geo.Betti.Zigzag
public import OAI.NumberTheory.Transcendence.Geo.Topos.CellH

/-!
# Center class

A cubical shell gives a class in constant sheaf cohomology with
integer coefficients. In particular, we attach such a class to a beacon
on its center (closed zero fiber). Its specification and naturality
require excision, abstracted here.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Shell Betti

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}

/-- Closed excision input. -/
class CenterExcision : Prop where
  excisive (A : Type) [AddCommGroup A] : Excisive (sheafTheory A) (fun _ => True)

namespace CubeShell

variable {D E : Cube ι ⥤ TopCat.{0}}

def seed (A : Type) [CommRing A] : Seed (sheafTheory A) :=
  (coeffUnit (TopSite Unit) (Cx.single 0 A)).H 0 ((Cx.single.HEquiv 0 A).symm 1)

variable (s : CubeShell r D) (t : CubeShell r E)

abbrev IsZeta (x : (topSites.pre D).H (Cube.baseCell ι) ℤ r) :=
  s.IsMark (sheafTheory ℤ) (seed ℤ) x

open Classical in
def zeta : (topSites.pre D).H (Cube.baseCell ι) ℤ r :=
  if h : ∃ x, s.IsZeta x then h.choose else 0

variable [CenterExcision]

lemma existsUnique_zeta : ∃! x, s.IsZeta x :=
  s.existsUnique_mark (CenterExcision.excisive ℤ) _ s.shell.regular_true

lemma isZeta : s.IsZeta s.zeta := by
  rw [zeta, dite_eq_left s.existsUnique_zeta.exists]
  exact (s.existsUnique_zeta.exists).choose_spec

lemma restrict_zeta (f : D ⟶ E)
    (h : s.shell.Maps t.shell (f.app Cube.empty).hom) :
    (topSites.preMap f).restrict (Cube.baseCell ι) ℤ r t.zeta = s.zeta :=
  s.existsUnique_zeta.unique (t.isZeta.pull f h) s.isZeta

end CubeShell

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S]

abbrev centerSites (F : Cube ι ⥤ SchFT R[X]) :=
  topSites.pre (F ⋙ centerSpace R)

namespace Beacon

variable {F : Cube ι ⥤ SchFT R[X]}

/-- Marked class in Zariski cohomology of the center. -/
def zeta (b : Beacon F r) : (centerSites F).H (Cube.baseCell ι) ℤ r :=
  b.center.zeta

variable {G : Cube ι ⥤ SchFT S[X]} {g : R[X] →+* S[X]}
  (a : SFT.CartNat (Sp.map g) G F) (hg : X ∣ g X)

abbrev centerSitesMap (a : SFT.CartNat (Sp.map g) G F) (hg : X ∣ g X) :
    (centerSites G).Map (centerSites F) :=
  topSites.preMap (centerMap a hg)

lemma restrict_zeta [CenterExcision] (b : Beacon F r) :
    (centerSitesMap a hg).restrict (Cube.baseCell ι) ℤ r b.zeta =
      (b.baseChange a hg).zeta :=
  (b.baseChange a hg).center.restrict_zeta b.center (centerMap a hg)
    (b.center_maps a hg)

end Beacon
end OAI.NumberTheory.Transcendence.MumfordTate.M
