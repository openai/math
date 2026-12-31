module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.River.Snowpack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight
import OAI.NumberTheory.Langlands.AG.GD.Stable

import OAI.NumberTheory.Langlands.AG.UniversallyClosed

public import OAI.NumberTheory.Langlands.AG.ECy.Cap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.BreezeOp

/-!
Wing isolation on thin loci.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Langlands

variable {R : Roster} {S : Shape R} {l m : ℕ} [NeZero l] [NeZero m]
variable {X Y : Space R.k} {f : X ⟶ S.atlas l}

section
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

lemma glint_scale (x : X (baseAlg R.k)) (q : ℚ) (z : ECy X (S.overhead l)) :
    S.wingMoment f x (q • z) = q * S.wingMoment f x z := by
  unfold wingMoment localDegree
  split
  · rw [map_smul,map_smul]
    simp [Op.localDegree]
  · simp

end

variable [ChartDimAPI R.k] [MeadowQP R.toGround]
variable (hx : Cup.Thin (S.gd l) (S.overhead l) f)
include hx

lemma thin_pqp : PerfectQP X :=
  (PQPProper.of_closedImm hx.charted flightPQP.charted hx.closed).rep
    (.id_horiz f) flightPQP

lemma glint [WingIsolation R] [RoomLaw R] (x : X (baseAlg R.k)) :
    IsolatedAt (f ≫ wing (f.app x)) ((ptIso _).hom ≫ ofPoint x) := by
  have a := ChartDimAPI.closed_immersion hx.closed
  have c := flightPQP (S:=S) (l:=l)
  have i : IsolatedAt f ((ptIso _).hom ≫ ofPoint x) :=
    ⟨_,isOpen_univ,Set.mem_univ _,fun _ _ h => ChartDimAPI.injective_pt a h⟩
  have w := wing_isolated c.charted (Reframe.equivariant_id _)
    hx.closed.finiteMap.universallyClosed.isClosedMap.isClosed_range hx.stable ?_
    (Set.Subset.refl _) x i
  · simpa using w
  rintro _ ⟨y,rfl⟩
  rw [hx.charted.dimCl_immersion c.charted a]
  have d := (dimCl_le_dim y).trans hx.dim
  rw [overhead_eq,dimBound_natCast] at d
  exact_mod_cast d

omit hx [MeadowQP R.toGround] in

lemma course_thin {A B : Space R.k} {G : GD A} {H : GD B}
    [ChowBM R.k] [Biv (Space R.k)] {p : A ⟶ B} {op : Op p} {n s : ℤ}
    (c : Course op (s - n)) (k : G.Map H p)
    {f : X ⟶ B} {g : Y ⟶ A} {u : Y ⟶ X} (r : IsPullback g u p f)
    (hx : Cup.Thin H n f) : Cup.Thin G s g where
  charted := c.stays r hx.charted
  dim := ((c.base r).dim hx.charted (by omega)).mpr hx.dim
  closed := ChartedAPI.closed_base hx.closed r.flip
  stable := by rw [r.range_ptMap]; exact hx.stable.preimage k


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
    [Good (pt R.k)]

    [WingIsolation R] [RoomLaw R]
    [ChowPointAPI R.k] [LocalDegreeAPI R.k] [R.Basis] [AngleLaw R]

lemma glint_rise [ECyAPI R.k] [FlatBasic R.k] [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E] [S.River]
    {h : (l : ℕ∞) ≤ m} {g : Y ⟶ S.atlas m} {u : Y ⟶ X}
    (r : IsPullback g u (S.forget h) f) (y : Y (baseAlg R.k)) (z : ECy X (S.overhead l)) :
    S.wingMoment g y (ECy.cap ((S.forgetOp h).base r) (S.overhead m) z) =
      S.wingMoment f (u.app y) z := by
  have c := (River.forget (S:=S) h).base r
  have hy := course_thin (River.forget h) (S.forgetMap h) r hx
  have := (thin_pqp hx).good
  have := (thin_pqp hy).good
  have e := ECy.eval_cap hx.charted hy.charted c.rep hy.dim
    (α:=(S.forgetOp h).base r) (by simpa using c.degree) (thin_pqp hx).chart (.id_horiz _) z
  unfold wingMoment
  rw [e]
  change localDegree _ _ (((S.forgetOp h).base r).eval _) _ = _
  rw [Op.base_eval]
  refine (S.wing_degree_raise h _ r.flip _ (glint hy y) _).trans ?_
  have d : (ptIso _).hom ≫ ofPoint (u.app y) = ((ptIso _).hom ≫ ofPoint y) ≫ u := by simp [ofPoint_comp]
  rw [d, ← comp_app, r.w]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
