module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Recital
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Harp

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic Polygon

variable {c : S.Center} {X : Space R.k} {G : GD X}
    {j : X ⟶ S.atlas 1}
    {J : G.Map (S.gd 1) j} {f : X ⟶ pit c} {F : G.Map (GD.discrete _) f}

abbrev harp (c : S.Center) (b : c.a.Block) (i : b.val.Edge) :=
  (flagKey b.val.wt i).pull
    (c.profile.castVelvet c.a R.k ≫ c.a.toPatch R.k b ≫ (b.val.patchIso R.k).hom)

abbrev zither (c : S.Center) (i : c.profile.Aux) :=
  grassKey.pull
    (c.profile.castDress c.a R.k ≫ pi.π _ i ≫ (c.profile.sashIso R.k i).hom)

namespace Recital

variable (d : Recital c J F)

def auxKeys (d : Recital c J F) (i : c.profile.Aux) :
    Keys R.p ((S.pane c.i (.inr i) ()).high.pull J) (zither c i) F where
  tone x := ((d.part x).x.before (.inr i) ()).val
  mark x := by
    change Etch _ _ ⊤ (((f.app x).2 i).kernel)
    rw [(d.decode x).tail]
    exact (d.part x).etch_aux i
  nat φ x := by rw [← d.nat]; rfl
  act h := ⟨_,(d.solo h).aux i,rfl⟩

lemma high {A : R.Alg} [PerfectRing A R.p]
    (b : c.a.Block) (i) (x : X A) :
    (harp c b i).high (f.app x) = chorus ((d.part x).leaf b i.castSucc) :=
  (d.decode x).leaf _ _

lemma low {A : R.Alg} [PerfectRing A R.p]
    (b : c.a.Block) (i) (x : X A) :
    (harp c b i).low (f.app x) = chorus ((d.part x).leaf b i.succ) :=
  (d.decode x).leaf _ _

def fwdKeys (d : Recital c J F) (b : c.a.Block) (i : b.val.Edge)
    (he : b.val.Active i) (h : b.val.forward = true) :
    Keys R.p (window c J b i).high (harp c b i) F where
  tone x := (d.part x).beat b i
  mark x := by
    rw [d.high,d.low]
    exact (d.part x).etch_fwd b i ((b.val.active_iff i).mp he) h
  nat φ x := by rw [← d.nat]; exact (d.part x).map_beat ..
  act w := ⟨_,(d.solo w).fwd _ _ h,rfl⟩

def revKeys (d : Recital c J F) (b : c.a.Block) (i : b.val.Edge)
    (he : b.val.Active i) (h : b.val.forward = false) :
    Keys R.p (window c J b i).low (harp c b i) F where
  tone x := (d.part x).leaf b i.castSucc
  mark x := by
    rw [d.high,d.low]
    exact (d.part x).etch_rev b i ((b.val.active_iff i).mp he) h
  nat φ x := by rw [← d.nat]; exact (d.part x).map_leaf ..
  act w := ⟨_,(d.solo w).rev _ _ h,(window c J b i).low_mat_dst _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Recital
