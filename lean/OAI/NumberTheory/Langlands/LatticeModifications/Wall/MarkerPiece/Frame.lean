module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris
public import OAI.NumberTheory.Langlands.AG.GD.GDCore
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.OpenDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}

/-- Indexing data of a true marked piece. The frame groupoid uses full Witt data and
full actors. No finite marker approximation in this definition.
-/
structure MarkerPiece (Y : Special O) (D : Setting R) where
  r : Reading D O
  s : Set Y.space.Pt
  radius : ℕ
  d : D.Stone

namespace MarkerPiece

section
variable (Y)

def frames : Space R.k where
  obj := RootPt Y
  map φ x := x.map φ
  map_id _ := RootPt.ext (Badge.map_id _) (Y.space.map_id _)
  map_comp _ _ _ := RootPt.ext (Badge.map_comp ..) (Y.space.map_comp ..)

def projection : frames Y ⟶ Y.space where
  app := RootPt.pt
  naturality _ _ := rfl

def action : Reframe ⊤ (S.zeroInput (frames Y)) where
  act a x h := RootPt.act x a h
  app_act _ _ _ := rfl
  act_one x := RootPt.act_one x
  act_mul _ _ _ _ _ := RootPt.act_mul ..
  map_act _ _ _ _ := RootPt.map_act ..

lemma equivariance : (action Y).Equivariant Y.act (projection Y) where
  le := le_top
  inputs _ := Y.input_zero _
  action _ _ _ := rfl

end

variable (p : MarkerPiece Y D)

structure Mem [PerfectRing A R.p] (x : RootPt Y A) : Prop where
  pole : S.PoleBound x.badge.pole p.radius
  event : p.d ∈ x.event p.r
  selected : (Y.space.onSet p.s).mem x.pt

lemma Mem.map {p : MarkerPiece Y D} [PerfectRing A R.p] [PerfectRing B R.p]
    {x : RootPt Y A} (h : p.Mem x) (φ : A ⟶ B) : p.Mem (x.map φ) where
  pole := by
    change S.PoleBound (x.badge.map φ).pole _
    rw [Badge.map_pole]
    exact fun i => (S.coreSub _ i).map φ (h.pole i)
  event := by
    have e : p.r.pick x.badge.inspector p.d = Y.map.app x.pt := h.event
    change p.r.pick (x.badge.map φ).inspector p.d = Y.map.app (Y.space.map φ x.pt)
    rw [← Badge.map_inspector, ← p.r.map, e, Y.map.naturality]
  selected := (Y.space.onSet _).map φ h.selected

def locus : Subsp ((frames Y).onCore R.p) where
  mem := p.Mem
  map φ _ h := h.map (core.map R.p φ)

abbrev space := p.locus.space

def map : p.space ⟶ Y.space :=
  p.locus.ι ≫ (frames Y).coreProj R.p ≫ projection Y

def gd : GD p.space :=
  ((action Y).gd.onCore R.p).restrict p.locus.ι

def mapGD : p.gd.Map Y.act.gd p.map :=
  (GD.restrictMap _ p.locus.ι).trans (((action Y).gd.coreProj R.p).trans (equivariance Y).map)

end MarkerPiece
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
