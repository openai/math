module

public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.PlumeIntro
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Boundary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FrameLens
public import OAI.NumberTheory.Langlands.AG.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Theatre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Keyed.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Tells.Beacon

/-!
# Street interface: marked prices from bare prices, return frame over through-depth
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Clip
variable {c : S.Center}

local notation "W" => WittVector R.p R.k

def desired (c : S.Center) (s : c.Charts W) : Goal S Setting.Compass where
  toll d _ C σ h U :=
    lens (c.showplace C σ h s (WittVector.map (algebraMap _ _)) 1) (d.roots U)

def panel (c : S.Center) : Panels S (theatre c) :=
  fun j => EPicR.cls (c.profile.castLine c.a R.k (c.idx.symm j)).quiet

structure Open (m : c.Chronicle) (z : c.Quill) (s : c.Charts W)
    (b : Book (theatre c) c.peg Setting.Compass) : Prop where
  portable (A : Ordnance S) {E : Setting R} (v : E.View A.D) (d : A.D.Compass)
    (d' : E.Compass) (n : ℕ+) (U : Set A.D.Stone) :
    (∀ l, v.project l ∈ U → d'.aim l = d.aim (v.project l)) →
    b.Portable A v d d' n U
  assets (A : Ordnance S) (d : A.D.Compass) (n : ℕ+) :
    m.market.Trade A () n → A.Usable → A.Epoch → A.Keyed →
    (h : m.Listed A.T n) → (m.latch _ _ h).Tells →
    b.Assets m.market A d () n (panel c) ∧
      b.Honest A d n z.closed.ideal (desired c s)

class API (S : Shape R) : Prop where
  books (c : S.Center) (m : c.Chronicle) (z : c.Quill) (s : c.Charts W) (fits : z.Fits s) :
    ∃ b, Open m z s b

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
