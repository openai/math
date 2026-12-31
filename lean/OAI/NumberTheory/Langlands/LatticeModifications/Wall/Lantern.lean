module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Sidelight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Leaf.Folio

import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen

/-!
Canvas assembly
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Roster
open Ground
variable (R : Roster) (m : ℕ) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def dialOp := R.chartOp _ (R.dial m)

variable [FlatBasic R.k] [R.Basis]

omit [FlatBasic R.k] in
lemma dial_canvas : Canvas (R.meadowOp _) (R.dialOp m) (R.dial m) :=
  ⟨R.dial_open m,rfl,(R.meadow_strong _).rep⟩

lemma tPin_canvas : Canvas (R.meadowOp _) (teich.orient ..) (R.tPin m) := by
  let I := Teich.Index R.n R.E m
  let T := Teich.basic R.k R.n R.E m
  let f : T ⟶ R.unitFlat I := (Teich.openSub ..).ι
  have hf : OpenImm f := Teich.openImm ..
  have b : IsPullback (R.tPin m) (perfection.proj _ T) (R.meadowFlat I) f := by
    have e := hf.cartesian R.p
    have h : IsPullback (R.tPin m) (𝟙 _) (R.meadowPerf I) (f.perfection R.p) :=
      .of_vert_isIso ⟨by simp [tPin,f,I]⟩
    exact h.paste_vert e
  have h : BSmooth (toPt (R.unitFlat I)) (Fintype.card I) := Basis.ordinary _
  have c : Canvas (flatOp (toPt _)) (flatOp (toPt _)) f :=
    ⟨hf,flatOp_thenAs h.flat hf.bsmooth.flat _,h.rep⟩
  have a : BEquiv (R.meadowFlat I) := Basis.core_equiv _
  rw [meadowOp_eq,teich.orient,dite_eq_left (a.base b)]
  have h := c.base a.op a.proper.rep b
  rw [a.op_base] at h
  exact h

lemma feed_canvas :
    Canvas (Op.tuple (fun _ => teich.orient ..)) (R.dialOp m) (R.feed m) := by
  refine Leaf.seed (Leaf.tuple (fun i => Prod.mk i) fun i =>
    Leaf.openCoord (R.tPin_canvas m) ?_) ?_ (R.dial_canvas m)

  · exact R.tPin_feed i
  · exact (Equiv.sigmaEquivProd _ _).bijective

end Roster

namespace Shape
open Ground
variable {R : Roster} (S : Shape R) (m : ℕ)

abbrev Sky := S.Rung ⊕ R.Dial m

def blue : S.balcony m ⟶ R.meadow (S.Sky m) where
  app z := Sum.elim z.1 z.2.1
  naturality _ _ := funext (by rintro (_|_) <;> rfl)

namespace Window

def sideBlue (j : S.Aux) (a : S.Side j) : S.Sky m := .inl (S.stroke j a)
def paneBlue (i : R.I) (a : S.PaneIdx i) : S.Sky m := .inl (S.paneInk i a)
def pinBlue (i : R.I) (a : Teich.Index R.n R.E m) : S.Sky m := .inr (i,a)

def cityBlue (i : R.I) := Sum.elim (paneBlue S m i) (pinBlue S m i)

lemma blue_bij : Function.Bijective
    (Sum.elim (fun a : Σ j, S.Side j => sideBlue S m a.1 a.2)
      (fun a : Σ i, S.PaneIdx i ⊕ Teich.Index R.n R.E m => cityBlue S m a.1 a.2)) := by
  constructor
  · rintro (⟨⟨i,j⟩,a⟩|⟨i,⟨j,a⟩|a⟩) (⟨⟨k,l⟩,b⟩|⟨k,⟨l,b⟩|b⟩) e
    all_goals
      first | (cases bijective_toRung.1 (Sum.inl.inj e) <;> rfl) | (cases e <;> rfl)
  · rintro (r|⟨i,a⟩)
    · obtain ⟨⟨i,(j|j),a⟩,rfl⟩ := bijective_toRung.2 r
      · exact ⟨.inr ⟨i,.inl ⟨j,a⟩⟩,rfl⟩
      · exact ⟨.inl ⟨⟨i,j⟩,a⟩,rfl⟩
    · exact ⟨.inr ⟨i,.inr a⟩,rfl⟩

end Window

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def skyOp := boxOp (prod.isPullback ..) (R.meadowOp S.Rung) (R.dialOp m)

variable [FlatBasic R.k] [R.Basis]

lemma blue_canvas : Canvas (R.meadowOp _) (S.skyOp m) (S.blue m) := by
  have e : Function.Bijective (Sum.elim Sum.inl Sum.inr : S.Sky m → _) := by
    convert Function.bijective_id using 1
    ext (_|_) <;> rfl
  rw [R.meadow_split e]
  exact (Canvas.ident (R.meadow_strong _).rep).box (R.dial_canvas m) _ _ rfl rfl

variable [ChainOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]
variable [ChainOrientationLaws R.p R.k R.n R.E] [PanelSliceLaw R.p R.k R.n R.E]
variable [JetOrientationLaws R.p R.k R.n R.E] [JetDigitIso R.p R.k R.n R.E]
variable [JetDigitLaw R.p R.k R.n R.E] [AuxSliceLaw R] [TrimOrientLaws R]

open Window

lemma overlook_canvas [∀ j, ZariskiSep (S.auxSlot j)]
    (b : ∀ j, BRep (toPt (S.auxSlot j))) (x : S.FullMat (baseAlg R.k)) :
    Canvas (S.trimOrient m) (S.skyOp m) (overlook x m) := by
  rw [S.trimOrient_split]
  refine Leaf.seed (Leaf.pair (S.split_trim _).flip
    (Leaf.tuple (sideBlue S m) (fun j => ?_)) (Leaf.tuple (cityBlue S m) (fun i => ?_)))
    (blue_bij S m) (S.blue_canvas m)
  · exact Leaf.comp (Leaf.meadow _ _) (torch_canvas x j m (b j)) (torch_side x j m)
  · refine Leaf.comp ?_ (pane_canvas x i m) (pane_tab x i)
    refine Leaf.pair _ (Leaf.meadow (S.blue m) (paneBlue S m i)) (Leaf.openCoord (R.tPin_canvas m) ?_)
    exact congrArg (prod.snd ≫ ·) (R.tPin_feed i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
