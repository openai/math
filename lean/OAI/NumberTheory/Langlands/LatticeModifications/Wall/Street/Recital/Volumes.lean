module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Instrument
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Timbre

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

namespace Recital
private abbrev μ (F : G.Map (GD.discrete _) f) (L : QC.Line (c.a.velvet R.k)) :=
  ((rest (L.pull (c.profile.castVelvet c.a R.k))).pull F).cls

private lemma neg (L : QC.Line (c.a.velvet R.k)) : μ F L.dual = -μ F L := by
  unfold μ
  change ((rest (L.pull _).dual).pull F).cls = _
  rw [rest_dual]
  rfl

variable [ChartedAPI R.k] (d : Recital c J F)
    (cx : Charted X) (ca : Charted G.arr)
include d cx ca

private lemma μdet (b : c.a.Block) (i : b.val.Edge) (he : b.val.Active i) :
    μ F (c.a.velvetDet R.k b i) =
      if b.val.forward then (window c J b i).high.line.cls
      else -(window c J b i).high.line.cls := by
  have r := (FlagB.hasRank_Gr _ b.val.wt i).pull
    (c.profile.castVelvet c.a R.k ≫ c.a.toPatch R.k b ≫ (b.val.patchIso R.k).hom)
  split
  · rename_i h
    exact (Chord.det cx ca (d.fwdKeys b i he h).chord r (weight_fwd _ _ he h)).symm
  · rename_i h
    have hf : b.val.forward = false := Bool.eq_false_iff.mpr h
    rw [← d.wind_low cx ca]
    exact (Chord.det cx ca (d.revKeys b i he hf).chord r (weight_rev _ _ he hf)).symm

private lemma body (b : c.a.Block) (i : b.val.Edge) (he : b.val.Active i) :
    EPic.pull F (rest (c.profile.castLine c.a R.k (.inl (b.val.edge i)))).cls =
      -EPic.pull J (S.panelLine ⟨c.i,.inl (b.val.edge i)⟩).cls := by
  change μ F (if (c.profile.word.get (b.val.edge i)).down then
      (c.a.ruff R.k (b.val.edge i)).dual else c.a.ruff R.k (b.val.edge i)) =
    -EPic.pull J
      (S.pane c.i (.inl (b.val.edge i)) (c.profile.word.get (b.val.edge i)).factor).high.line.cls
  rw [c.a.ruff_edge _ _ _ he,(b.val.active_iff i).mp he]
  cases hf : b.val.forward <;>
    cases hd : ((S.profile c.i).word.get (b.val.edge i)).down <;>
      simp [Polygon.step,-List.get_eq_getElem,hf,hd,neg,d.μdet cx ca b i he] <;> rfl

lemma leg (i : c.profile.Leg) :
    EPic.pull F (rest (c.profile.castLine c.a R.k (.inl i))).cls =
      -EPic.pull J (S.panelLine ⟨c.i,.inl i⟩).cls := by
  obtain ⟨⟨b,k,h⟩,rfl⟩ := c.a.active_bijective.surjective i
  exact d.body cx ca _ _ h

lemma aux (i : c.profile.Aux) :
    EPic.pull F (rest (c.profile.castLine c.a R.k (.inr i))).cls =
      EPic.pull J (S.panelLine ⟨c.i,.inr i⟩).cls :=
  (Chord.single cx ca (M := c.profile.castLine c.a R.k (.inr i))
    (d.auxKeys i).chord (cardinal _ _ rfl)).symm

lemma volume (i : c.profile.Panel) :
    EPicR.pull F (EPicR.cls (rest (c.profile.castLine c.a R.k i))) =
      EPicR.pull J (S.widthPart ⟨c.i,i⟩) := by
  unfold EPicR.cls
  rw [EPicR.pull_of]
  cases i with
  | inl i =>
    rw [d.leg cx ca, map_neg, ← EPicR.pull_of, ← map_neg]
    rfl
  | inr i =>
    rw [d.aux cx ca, ← EPicR.pull_of]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Recital
