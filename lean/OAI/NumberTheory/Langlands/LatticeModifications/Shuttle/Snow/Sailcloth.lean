module
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Catalog
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Climate

/-!
# Stamp receipts for winter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

open Probe _root_.CategoryTheory DG
variable {d : A → ℕ}

variable {s : Set (A → ℚ)}
variable [Db.Law]

abbrev tag (μ : Stamp M) (c : Raw H v) := μ.batch.mul (place c)
abbrev ribbon {c c' : Raw H v} (μ : Stamp M) (f : c ⟶ c') :
    Link v (tag μ c) (tag μ c') :=
  ((quill H.st.U v H.region H.Grown).link f).wl μ.batch

section solo

variable (p : Staff H.st.U v d s) (μ : Stamp M)

abbrev soloPlate (c : Raw H v) (z) := (tag μ c).mul (p.tile z)

def soloLive (c : Raw H v) (z : SubLine d s) :=
  H.st.F.White (c.grain.width + A.extend z.level) ∧
    Quilt.Clear H.st.U v (soloPlate p μ c z)

structure SoloAt (c : Raw H v) (F : SubLine d s ⥤ (vista H.st.U v).Obj) where
  add : F.Additive
  face z (h : soloLive p μ c z) :
    Print H.st.U v (soloPlate p μ c z) (F.obj z)
  edge z z' h h' i :
    Stroke (face z h) (face z' h') ((p.line z z' i).wl _)
      (F.map (SubLine.edge z z' i))

structure Single (L : Raw H v ⥤ SubLine d s ⥤ (vista H.st.U v).Obj) where
  row c : SoloAt p μ c (L.obj c)
  stitch {c c'} (f : c ⟶ c') z h h' :
    Stroke ((row c).face z h) ((row c').face z h')
      ((ribbon μ f).wr _) ((L.map f).app z)

end solo

variable (p : Staff H.st.U v d s) (w : Staff H.st.U v d polar.set) (μ : Stamp M)

abbrev pairPlate (c : Raw H v) (z y) :=
  (tag μ c).mul ((p.tile z).mul (w.tile y))

def pairLive (c : Raw H v) (z : SubLine d s) (y : Pole d) :=
  H.st.F.White (c.grain.width + (A.extend z.level + A.extend y.level)) ∧
    Quilt.Clear H.st.U v (pairPlate p w μ c z y)

structure Double (J : Raw H v ⥤ SubLine d s ⥤ Pole d ⥤ (vista H.st.U v).Obj) where
  row c : (J.obj c).Additive
  add c z : ((J.obj c).obj z).Additive
  face c z y (h : pairLive p w μ c z y) :
    Print H.st.U v (pairPlate p w μ c z y) (((J.obj c).obj z).obj y)
  stitch {c c'} (f : c ⟶ c') z y h h' :
    Stroke (face c z y h) (face c' z y h')
      ((ribbon μ f).wr _) (((J.map f).app z).app y)
  hori c z z' i y h h' :
    Stroke (face c z y h) (face c z' y h')
      (((p.line z z' i).wr _).wl _)
      (((J.obj c).map (SubLine.edge z z' i)).app y)
  vert c z y y' i h h' :
    Stroke (face c z y h) (face c z y' h')
      (((w.line y y' i).wl _).wl _)
      (((J.obj c).obj z).map (SubLine.edge y y' i))

def Returns (h : I → Tokens) : Prop :=
  ∀ (ν : Stamp M) (c : Raw H v), ν.Normal H.st →
    H.st.Before c.grain.w ν.text → H.st.Before h ν.text →
    ∃ F, Nonempty (SoloAt w ν c F) ∧ Long F

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
