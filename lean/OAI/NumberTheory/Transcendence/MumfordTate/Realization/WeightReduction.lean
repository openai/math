module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Source
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Pack
import OAI.NumberTheory.Transcendence.Geo.Proj.Coprod

/-!
# Weights by cell cuts

Suppose geometric systems admit proper sources, and the Hodge action
is exhaustive and gives the expected weights on smooth projective
singletons. Then weights are subobjects. Further, pure systems arise
from smooth projective singletons.

On a proper cell the argument uses:

* exactness on cell cuts;
* packing a homogeneous layer into a single smooth projective
  disjoint union;
* linear algebra of weight bounds in exact sequences;
* range and kernel for the degree cuts are exactly the corresponding
  weights;
* applying two cuts isolates a weight.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MumfordTate.FrameRule
open Cell Groups

local notation "s" => algebraMap ℚ ℂ

variable {K : IntermediateField ℚ ℂ} {I : Type*}

public structure WeightInput (R : FrameRule K I) (h : HT → I) (t : RSys K I Unit) : Prop where
  natural : R.Natural
  tate : R.Geometric t
  action : t.TateAction h
  exhausts {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n} :
    R.Geometric X → X.Exhausts h
  pure {A : SchFT ℚ} (ha : Smooth A.π) (hp : IsProjective A.π) {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] (r : (single A).Frames s i n) :
    (R.obj r).PureWeight h i

variable {R : FrameRule K I} {h : HT → I} {t : RSys K I Unit}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m} {w i a : ℤ} {A : Cell (SchFT ℚ)}

public lemma From.subquotient (hx : R.From t A i a X) (h : Y.Subquotient X) :
    R.From t A i a Y := by
  obtain ⟨m,r,hr⟩ := hx
  exact ⟨m, r, h.trans hr⟩

public lemma PureSource.subquotient (hx : R.PureSource t w X) (h : Y.Subquotient X) :
    R.PureSource t w Y := by
  obtain ⟨A,i,a,ha,hp,e,hr⟩ := hx
  exact ⟨A, i, a, ha, hp, e, hr.subquotient h⟩

private abbrev Proper (A : Cell (SchFT ℚ)) :=
  ∀ j, Smooth (A.X j).π ∧ IsProjective (A.X j).π

omit [DecidableEq m] in
private theorem exact_cut (c : A.Cut) {l : Type} [DecidableEq l] [Fintype l]
    (u : c.high.Frames s i l) (r : A.Frames s i n) (v : c.low.Frames s i m) :
    Function.Exact (pullMat s c.proj u.b r.b).mulVec (pullMat s c.incl r.b v.b).mulVec :=
  (LinearMap.exact_toMatrixOver_mulVec ..).mpr ((c.shortExact _).exact_mid _)

namespace WeightInput

variable (H : R.WeightInput h t) (a)

include H

private theorem exh (r : A.Frames s i n) : ((R.obj r).tateTwist t a).Exhausts h :=
  H.exhausts (R.closed.tateTwist (R.geometric_rat r) H.tate a)

public theorem pureWeight_of_source (hx : R.PureSource t w X) : X.PureWeight h w := by
  obtain ⟨_, _, _, ha, hp, rfl, _, r, hr⟩ := hx
  exact ((H.pure ha hp r).tateTwist H.action _).subquotient hr

private theorem pull {B : Cell (SchFT ℚ)} (f : B ⟶ A)
    (r : A.Frames s i n) (v : B.Frames s i m) :
    ((R.obj r).tateTwist t a).IsHom ((R.obj v).tateTwist t a) (pullMat s f r.b v.b) :=
  (H.natural.pull .rat f r v).tateTwist t a

variable [Frames.Existence]

private theorem homogeneous (ha : Proper A) (r : A.Frames s i n)
    (d : ℤ) (hd : ∀ j, A.deg j = d) :
    R.PureSource t (i - d - 2*a) ((R.obj r).tateTwist t a) := by
  let B := ∐ A.X
  let : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have sm : Smooth B.π :=
    (SFT.sigma_local_iff (P := @Smooth) _).mpr (fun j => (ha j).1)
  have pj : IsProjective B.π :=
    (SFT.isProjective_sigma _).mpr (fun j => (ha j).2)
  obtain ⟨m,⟨v⟩⟩ := (single B).exists_frames s (i-d)
  obtain ⟨_,⟨u⟩⟩ := ((single B).shift d).exists_frames s i
  refine ⟨B, i-d, a, sm, pj, rfl, FI.of (Fin m), v, ?_⟩
  have e : d + (i-d) = i := add_sub_cancel _ _
  refine .trans (.of_epi (H.pull a (A.pack hd) u r) ?_)
    (.of_mono ((H.natural.shift .rat e u v).tateTwist t a) ?_)
  · exact (LinearMap.surjective_toMatrixOver_mulVec ..).mpr
      (A.bijective_pull_pack hd _ ℚ i).2
  · exact (LinearMap.injective_toMatrixOver_mulVec ..).mpr ((single B).shiftB _ _ e).injective

private theorem bounds (ha : Proper A) (r : A.Frames s i n) (w : ℤ) :
    ((∀ j, i - A.deg j - 2*a ≤ w) → ((R.obj r).tateTwist t a).W h w = ⊤) ∧
    ((∀ j, w < i - A.deg j - 2*a) → ((R.obj r).tateTwist t a).W h w = ⊥) := by
  induction A using peelInduction generalizing n with
  | base A =>
    have p (z : ℤ) : ((R.obj r).tateTwist t a).PureWeight h z := by
      obtain ⟨d,rfl⟩ : ∃ d, i - d - 2*a = z := ⟨i - z - 2*a, by omega⟩
      exact H.pureWeight_of_source (H.homogeneous a ha r d isEmptyElim)
    exact ⟨fun _ => (p w).W_top (H.exh a r), fun _ => (p (w+1)).W_eq_bot (by omega)⟩
  | peel A j hj ih =>
    let c := A.peel j hj
    obtain ⟨_,⟨u⟩⟩ := c.high.exists_frames s i
    obtain ⟨_,⟨v⟩⟩ := c.low.exists_frames s i
    have pu := H.pureWeight_of_source
      (H.homogeneous a (A := c.high) (fun k => ha k.val) u (A.deg j)
        (fun k => by rw [A.eq_tip j hj k]; rfl))
    obtain ⟨top, bot⟩ := ih (fun k => ha k.val) v
    have ex := exact_cut c u r v
    constructor
    · intro e
      exact RSys.W_top_of_exact (H.exh a r) (H.pull a c.proj u r) (H.pull a c.incl r v) ex
        (top_unique ((pu.W_top (H.exh a u)).ge.trans (RSys.mono_W _ _ (e j))))
        (top (fun k => e k.val))
    · intro e
      exact RSys.W_bot_of_exact (H.exh a u) (H.pull a c.proj u r) (H.pull a c.incl r v) ex
        (pu.W_eq_bot (e j)) (bot (fun k => e k.val))

private theorem cut_weight (ha : Proper A) (r : A.Frames s i n)
    (d w : ℤ) (e : w + 1 = i - d - 2*a)
    {l : Type} [DecidableEq l] [Fintype l]
    (u : (A.through d).high.Frames s i l) (v : (A.through d).low.Frames s i m) :
    (pullMat s (A.through d).proj u.b r.b).mulVecLin.range =
        ((R.obj r).tateTwist t a).W h w ∧
    (pullMat s (A.through d).incl r.b v.b).mulVecLin.ker =
        ((R.obj r).tateTwist t a).W h w := by
  let c := A.through d
  have htop := (H.bounds a (A := c.high) (fun k => ha k.val) u w).1
    (fun k => by have : d < c.high.deg k := A.through_high d k; omega)
  have hbot := (H.bounds a (A := c.low) (fun k => ha k.val) v w).2
    (fun k => by have : c.low.deg k ≤ d := A.through_low d k; omega)
  have ex := exact_cut c u r v
  have ee := RSys.range_eq_W_of_exact (H.pull a c.proj u r) (H.pull a c.incl r v) ex htop hbot
  exact ⟨ee, (mat_exact_iff.mp ex).trans ee⟩

public theorem weights (hx : R.ProperSource t X) : X.Weights h := by
  obtain ⟨A,i,a,ha,m,r,hs⟩ := hx
  refine RSys.Weights.subquotient ⟨H.exh a r, fun w => ?_⟩ hs
  let d := i - (w + 1) - 2*a
  obtain ⟨_,⟨u⟩⟩ := (A.through d).high.exists_frames s i
  obtain ⟨_,⟨v⟩⟩ := (A.through d).low.exists_frames s i
  rw [← (H.cut_weight a ha r d w (by dsimp [d]; omega) u v).1]
  exact (H.pull a _ u r).range

public theorem pure_source (hx : R.ProperSource t X) (hw : X.PureWeight h w) :
    R.PureSource t w X := by
  obtain ⟨A,i,a,ha,m,r,hs⟩ := hx
  -- Isolate the layer at degree d.
  obtain ⟨d,e⟩ : ∃ d, w = i - d - 2*a := ⟨i - w - 2*a, by omega⟩
  -- discard terms above d (lower weights)
  let c := A.through d
  obtain ⟨_,⟨u⟩⟩ := c.high.exists_frames s i
  obtain ⟨_,⟨v⟩⟩ := c.low.exists_frames s i
  have hlow := hs.of_ker_le_W (H.exh a r) (H.pull a c.incl r v)
    (H.cut_weight a ha r d (w-1) (by omega) u v).2.le (hw.W_eq_bot (by omega))
  -- inside terms at most d, keep terms above d-1
  let c' := c.low.through (d-1)
  obtain ⟨_,⟨u'⟩⟩ := c'.high.exists_frames s i
  obtain ⟨_,⟨v'⟩⟩ := c'.low.exists_frames s i
  have hhigh := hlow.of_W_le_range (H.exh a v) (H.pull a c'.proj u' v)
    (H.cut_weight a (A := c.low) (fun k => ha k.val) v (d-1) w (by omega) u' v').1.ge
    (hw.W_top ((H.exh a r).subquotient hs))
  rw [e]
  refine (H.homogeneous a (A := c'.high) (fun k => ha k.val.val) u' d ?_).subquotient hhigh
  intro k
  have : c'.high.deg k ≤ d := A.through_low d k.val
  have : d - 1 < c'.high.deg k := c.low.through_high (d-1) k
  omega

end WeightInput
end OAI.NumberTheory.Transcendence.MumfordTate.FrameRule
