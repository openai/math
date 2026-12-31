module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPostmark
public import OAI.NumberTheory.Langlands.LatticeModifications.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.TileOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry

/-! # A center in the return atlas -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} (σ : E ≃ E)
    {w : List (Step n E)} (c : Mosaic w) (a : ℕ) (t l : ℕ∞)

abbrev eye := pb (c.tileChain p k)
    (returnLeg.path w l (latSpace.F p k n 1 σ) (𝟙 _))

def iris : c.eye p k σ l ⟶ c.tile p k := pb.fst ..

def lid : c.eye p k σ l ⟶ uAtlas p k σ w l := pb.snd ..

lemma eye_pb :
    IsPullback (c.iris p k σ l) (c.lid ..) (c.tileChain ..) (returnLeg.path ..) :=
  pb.isPullback ..

instance : Mono (c.lid p k σ l) := (c.eye_pb ..).mono_snd_of_mono

def stare : c.eye p k σ l ⟶ uAtlas p k σ ([] : List (Step n E)) l :=
  returnLeg.lift (c.lid .. ≫ returnLeg.base ..)
    (c.iris .. ≫ c.tileBase .. ≫ chain.nil ..) (c.lid .. ≫ returnLeg.clutch ..)
    (by simp; rw [← tileChain_src,(c.eye_pb ..).w_assoc,returnLeg.src])
    (by simp) (by simp [chain.tgt_nil]; rw [← tileChain_tgt,(c.eye_pb ..).w_assoc])


abbrev views := pb (pieceProject p k σ w a t l) (c.lid ..)

def glimpse : c.views p k σ a t l ⟶ piece p k σ w a t l := pb.fst ..

def see : c.views p k σ a t l ⟶ c.eye p k σ l := pb.snd ..

lemma views_pb :
    IsPullback (c.glimpse p k σ a t l) (c.see ..) (pieceProject ..) (c.lid ..) :=
  pb.isPullback ..

variable [Finite E] {a t l} (r : MarkRange w a t l)

omit [Finite E] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.MarkRange.empty (r : MarkRange w a t l) :
    MarkRange ([] : List (Step n E)) a t l :=
  ⟨(Nat.cast_le.mpr (by simp)).trans r.path,r.clutch⟩

lemma views_root_pb :
    IsPullback (c.glimpse .. ≫ root p k σ r) (c.see ..)
      (oak.clutch ..) (c.stare .. ≫ returnLeg.clutch ..) :=
  (c.views_pb ..).paste_horiz (root_pb ..)

def sight : c.views p k σ a t l ⟶ piece p k σ ([] : List (Step n E)) a t l :=
  (root_pb p k σ r.empty).lift (c.glimpse .. ≫ root p k σ r) (c.see .. ≫ c.stare ..)
    (by rw [Category.assoc (c.see ..)]; exact (c.views_root_pb p k σ r).w)

@[reassoc] lemma sight_root :
    c.sight p k σ r ≫ root p k σ r.empty = c.glimpse .. ≫ root p k σ r :=
  (root_pb ..).lift_fst ..

lemma sight_pb :
    IsPullback (c.sight p k σ r) (c.see ..) (pieceProject ..) (c.stare ..) :=
  .of_right (by rw [sight_root]; exact c.views_root_pb ..)
    ((root_pb ..).lift_snd ..) (root_pb ..)

def peek : c.views p k σ a t l ⟶ pegs p k n σ a :=
  c.sight p k σ r ≫ pb.snd ..

@[reassoc] lemma peek_last :
    c.peek p k σ r ≫ bounded.last .. = c.glimpse .. ≫ pb.snd .. ≫ bounded.last .. := by
  rw [peek,Category.assoc, ← (root_tip_pb p k σ r.empty).w,sight_root_assoc,
    (root_tip_pb ..).w]

variable {p k σ} (z : Postmark p k n σ a)

abbrev sector := pb z.peg (c.peek p k σ r)

def select : c.sector r z ⟶ c.views p k σ a t l := pb.snd ..

lemma sector_pb : IsPullback (toPt _) (c.select r z) z.peg (c.peek p k σ r) :=
  pb.isPullback ..

def glance := c.select r z ≫ c.glimpse ..

def look := c.select r z ≫ c.see ..

@[reassoc] lemma glance_pieceProject :
    c.glance r z ≫ pieceProject .. = c.look r z ≫ c.lid .. := by
  rw [glance,look,Category.assoc,Category.assoc,(c.views_pb ..).w]

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
