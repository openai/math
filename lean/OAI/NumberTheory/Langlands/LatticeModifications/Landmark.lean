module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedMotion
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.TeichKey
public import OAI.NumberTheory.Langlands.AG.ChowChart

/-! # Local calibration of the marker orientation -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X : Space k} {a t l : ℕ} {A B : CommAlgCat.{0} k}

namespace uBranch

/-- Fiber over (y, standard lattice). -/
abbrev stand (t l : ℕ∞) (f : X ⟶ marked p k σ w) (y : pt k ⟶ X) :=
  pb (portal t l f) (prod.lift y (latSpace.stdHom ..))

variable {f : X ⟶ marked p k σ w} {y : pt k ⟶ X}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)

omit [Finite E] in
lemma stand_std (d : stand t l f y A) :
    ((project ..).app d.val.1).base = latSpace.std p n E A :=
  congrArg Prod.snd d.property

def turn (z : teich p k n E l A) (d : stand t l f y A) :
    stand t l f y A :=
  ⟨(move r hf le_top ((teich.arrow ..).app z) d.val.1
      ((teich.src_arrow ..).trans (stand_std d).symm), d.val.2), by
    apply Prod.ext
    · have e := congrArg Prod.fst d.property
      exact e
    · exact teich.tgt_arrow ⊤ z⟩

lemma turn_move {m : ℕ∞} (h : uAtlas.Room w l m)
    (z : teich p k n E l A) (d : stand t l f y A) :
    (turn r hf z d).val.1 =
      move r hf h ((teich.arrow ..).app z) d.val.1
        ((teich.src_arrow ..).trans (stand_std d).symm) := by
  have b := lowerOver_move r hf (m := ⊤) le_top ((teich.arrow ..).app z) d.val.1
    ((teich.src_arrow ..).trans (stand_std d).symm) r h le_rfl le_rfl le_top (by
      rw [teich.lower_arrow,lowerOver_refl,id_app,stand_std,teich.src_arrow])
  simp only [teich.lower_arrow,lowerOver_refl,id_app] at b
  exact b

lemma map_turn (φ : A ⟶ B) (z : teich p k n E l A) (d : stand t l f y A) :
    (stand ..).map φ (turn r hf z d) =
      turn r hf ((teich ..).map φ z) ((stand ..).map φ d) := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  change (over ..).map φ (move r hf ..) = move r hf ..
  erw [map_move]
  simp only [← Hom.naturality]
  rfl

lemma turn_origin (x : pt k A) (d : stand t l f y A) :
    turn r hf ((teich.origin ..).app x) d = d := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  simp only [turn, teich.arrow_origin]
  exact move_refl ..

def landmark (d : pt k ⟶ stand t l f y) : teich p k n E l ⟶ stand t l f y where
  app z := turn r hf z (d.app ())
  naturality φ z := by erw [map_turn, ← Hom.naturality]; rfl

@[reassoc]
lemma origin_landmark (d : pt k ⟶ stand t l f y) :
    teich.origin .. ≫ landmark r hf d = d :=
  Space.hom_ext fun _ x => turn_origin r hf x (d.app x)

end uBranch

open uBranch
variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
variable [MarkerOrientation p k n E]

def uBranch.standOrient (t l : ℕ) (f : X ⟶ marked p k σ w) (y : pt k ⟶ X) :
    Op (stand t l f y).toPt :=
  (orient t l f).base (pb.isPullback ..)

variable (p k n E) in
class LandmarkLaw : Prop where
  chart {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ} (r : MarkRange w a t l)
      {X : Space k} {f : X ⟶ marked p k σ w} (hf : marked.MapsBounded f a)
      {y : pt k ⟶ X} (d : pt k ⟶ stand t l f y) :
    ChartAt (landmark r hf d) (teich.origin ..) (teich.orient ..) (standOrient t l f y)

end OAI.NumberTheory.Langlands.LatticeModifications
