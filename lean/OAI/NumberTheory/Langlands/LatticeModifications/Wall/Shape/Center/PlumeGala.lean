module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FrameLens
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Graph

/-!
# Marked flare
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

variable {R : Roster} {S : Shape R} (c : S.Center)
open AG

abbrev Pavilion := c.Charts (WittVector R.p R.k)

/-- Data to assign a marked flare to the given marker, pose chart and graph coefficients.
In particular the flare graph and toll goals are prescribed in advance. -/
structure Jamboree (z : c.Quill) (s : c.Pavilion) (q : c.Ink) where
  form : StencilForm S.dim ((S.Panel → ℝ) × ℝ)
  aperture : ℝ
  Prices {A : Ordnance S} (r : A.D.Compass) (n : ℕ+) (U : Set A.D.Stone) (X : A.Rig)
    (e : VDivR X.farm.param) : Prop
  maker : Regalia S.Panel
  seer : Regalia S.Panel

variable {c} {z : c.Quill} {s : c.Pavilion} {q : c.Ink}

def Jamboree.flare (g : c.Jamboree z s q) : S.Flare where
  form := g.form
  aperture := g.aperture
  Prices := @g.Prices
  Seal := Setting.Compass
  toll r _ C σ h U :=
    lens (c.showplace C σ h s (WittVector.map (algebraMap _ _)) 1) (r.roots U)
  base := c
  m := z.m
  pos := lt_trans c.pos z.pos
  dim := c.dim_quill z
  maker := g.maker
  seer := g.seer
  graphCoeff := q
  scale := 1

lemma Jamboree.graph (g : c.Jamboree z s q) :
    g.flare.graph = c.blended q := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
