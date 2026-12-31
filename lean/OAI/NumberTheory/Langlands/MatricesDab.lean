module
public import OAI.NumberTheory.Langlands.AG.BundTensor
public import OAI.NumberTheory.Langlands.AG.QC.Sec

public import OAI.NumberTheory.Langlands.LatticeModifications.PaneSides
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.NumberMap
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-! # Ink maps on the two-step pair -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.pair
open chain AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (x y : Step n E)

instance [Finite E] (u v : List (Step n E)) : PerfectLocal p (pair p k u v) := by
  unfold pair
  infer_instance

abbrev dabSystem :=
  GhostSystem.trivial p (GD.discrete (pair p k [x,y] [y,x])) n

def pen (t i : Bool) : (dabSystem p k x y).Lat where
  atPt a := lat.lattice ((side p k x y t ≫ slot p k y i).app a y.factor)
  map φ a := by
    apply Lat.pt_bijective.injective
    rw [Lat.pt_map, lat.pt_lattice, lat.pt_lattice, Space.Hom.naturality]
    rfl
  act _ := Lat.gauge_one _

lemma pen_down (t : Bool) :
    GhostSystem.Lat.Down y.rank (pen p k x y t y.down) (pen p k x y t (!y.down)) := by
  intro _ _ a
  rw [← Lat.pt_down]
  unfold pen
  simp only [lat.pt_lattice]
  have h := ((side p k x y t).app a).edge_single
  cases d : y.down
  · exact h.up d
  · exact h.down d

variable [Finite E]

abbrev pageE (t : Bool) : EQC (GD.discrete (pair p k [x,y] [y,x])) :=
  (pen p k x y t y.down).quot _ (pen_down p k x y t).le

/-- Residue gap on one side, top lattice modulo bottom. -/
abbrev page (t : Bool) : QC (pair p k [x,y] [y,x]) := (pageE p k x y t).val

lemma page_rank (t : Bool) : (page p k x y t).HasRank y.rank :=
  (pen_down p k x y t).hasRank

omit [Finite E] in
lemma number (t i : Bool) :
    (pen p k x y t i).Number (ink p x t) (pen p k x y (!t) i) :=
  fun _ _ a _ => ink_mem i t _ a

def dabE (t : Bool) : pageE p k x y t ⟶ pageE p k x y (!t) :=
  GhostSystem.Lat.numberMap _ _ (number ..) (number ..)

/-- The ink-induced map on pages. -/
def dab (t : Bool) : page p k x y t ⟶ page p k x y (!t) :=
  (dabE p k x y t).hom

variable {p k x y} {A : CommAlgCat.{0} k} [PerfectRing A p]

abbrev writePage (t : Bool) (a : pair p k [x,y] [y,x] A) :=
  (pen p k x y t y.down).proj _ (pen_down p k x y t).le a

lemma dab_writePage (t : Bool) (a : pair p k [x,y] [y,x] A) (v) :
    (dab p k x y t).app a (writePage t a v) =
      writePage (!t) a ⟨ink p x t • v.val,number p k x y t y.down a v.2⟩ :=
  GhostSystem.Lat.numberMap_proj _ _ (number ..) (number ..) _ _

end OAI.NumberTheory.Langlands.LatticeModifications.pair

namespace OAI.NumberTheory.Langlands.AG.QC

def homNote {k : Type} [CommRing k] {X : Space k} (M : Bund X) {N : QC X}
    (f : M.obj ⟶ N) : (homObj M N).Sec where
  eval := f.appL
  naturality φ h := (M.obj.isBC φ h).ext fun v =>
    ((M.obj.isBC φ h).mapHom_apply (N.mapL φ h) (f.appL _) v).trans (f.naturality φ h v).symm

end OAI.NumberTheory.Langlands.AG.QC

namespace OAI.NumberTheory.Langlands.LatticeModifications.pair
open AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} (x y : Step n E) [Finite E]

abbrev pageBund (t : Bool) : Bund (pair p k [x,y] [y,x]) :=
  ⟨page p k x y t, (page_rank p k x y t).isBundle⟩

abbrev bottle (t : Bool) :=
  QC.homObj (pageBund p k x y t) (page p k x y (!t))

def blot (t : Bool) : (bottle p k x y t).Sec :=
  QC.homNote _ (dab p k x y t)

lemma bottle_rank (t : Bool) (hy : y.rank = 1) : (bottle p k x y t).HasRank 1 := by
  convert QC.HasRank.homObj (E := pageBund p k x y t) (page_rank ..) (page_rank p k x y (!t))
  rw [hy, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.pair
