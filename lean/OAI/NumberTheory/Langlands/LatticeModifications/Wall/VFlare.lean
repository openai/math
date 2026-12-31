module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge
public import OAI.NumberTheory.Langlands.AG.LocalPush
public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
Singleton wing calibration.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


lemma pqpp_finite_through {k : Type} [Field k] [ChartedAPI k]
    {X Y Z : Space k} (hx : PerfectQP X) (hy : PerfectQP Y)
    {f : X ⟶ Y} (g : Y ⟶ Z) (h : FiniteMap (f ≫ g)) :
    PQPProper f :=
  letI := hx.qcSepScheme
  letI := hy.qcSepScheme
  ⟨hx.rep hy.charted _, separated _, (FiniteMap.of_comp h (separated _)).universallyClosed⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma glint_bpt {k : Type} [Field k] {X : Space k} (x : X (baseAlg k)) :
    bpt ((ptIso _).hom ≫ ofPoint x) = ratPt x := by
  simp [bpt,basePt,ratPt]

namespace Shape
variable {R : Roster} {S : Shape R} {l m : ℕ} [NeZero l] [NeZero m]
variable {X Y : Space R.k} {f : X ⟶ S.atlas l}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
    [Good (pt R.k)]
    [ChartDimAPI R.k] [MeadowQP R.toGround]
    [WingIsolation R] [RoomLaw R]
    [ChowPointAPI R.k] [LocalDegreeAPI R.k] [R.Basis] [AngleLaw R]

variable [ECyAPI R.k] [FlatAPI R.k] [CycleAPI R.k] [ChowModelAPI R.k]

omit [LocalDegreeAPI R.k] [AngleLaw R] in
lemma glint_push (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    (hy : PerfectQP Y) {d : Y ⟶ X} (hd : PQPProper d) (x : X (baseAlg R.k))
    {I : Type} [Fintype I] (ys : I → Y (baseAlg R.k)) (yi : Function.Injective ys)
    (r : Set.range ys = {y | d.app y = x}) (z : ECy Y (S.overhead l)) :
    S.wingMoment f x (ECy.push d z) =
      ∑ i : I, S.wingMoment (d ≫ f) (ys i) z := by
  have hp := thin_pqp hx
  have := hp.good
  have := hy.good
  have := (R.meadow_strong (S.Wing l)).rep.source
  have e (i : I) : d.app (ys i) = x := r.subset ⟨i,rfl⟩
  let s := fun i => (ptIso _).hom ≫ ofPoint (ys i)
  unfold wingMoment
  rw [ECy.eval_push hd hp.chart (.id_horiz _), localDegree_push
      (ChartChowAPI.bproper hd hy.charted hx.charted) (glint hx x) s
      (fun i => by simp [s,ofPoint_comp,e]) ?_ ?_
      _ ((pt_duality R.k).strong (R.meadow_strong (S.Wing l)))]
  · simp only [comp_app,e,Category.assoc]; rfl
  · simp only [s, Function.comp_def, glint_bpt]
    exact hy.charted.ratPt_injective.comp yi
  · simp only [s, Function.comp_def, glint_bpt]
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      by_contra g
      have k : IsClosed (Set.range fun i => ratPt (ys i)) := by
        rw [Set.range_eq_iUnion]
        exact isClosed_iUnion_of_finite (fun _ => hy.charted.isClosed_ratPt _)

      obtain ⟨y,h,j⟩ := hy.exists_ratPt
        (((hx.charted.isClosed_ratPt x).preimage (continuous_ptMap d)).isLocallyClosed.inter
          k.isOpen_compl.isLocallyClosed) ⟨u,hu,g⟩
      have m : d.app y = x := hx.charted.ratPt_injective ((ptMap_ratPt d y).symm.trans h)
      obtain ⟨i,p⟩ := r.symm.subset (show y ∈ _ from m)
      exact j ⟨i,congrArg ratPt p⟩
    · rintro _ ⟨i,rfl⟩
      exact (ptMap_ratPt d _).trans (congrArg ratPt (e i))

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [MarkerOrientation R.p R.k R.n R.E]
    [S.CruiseLaw] [S.River] [S.Store] [S.PortLaw]
    [S.Tidy] [TrimOrientLaws R] [S.WindowLaw] [OpenSurjAPI R.k]
    [MarkerOrientationLaws R.p R.k R.n R.E] [LandmarkLaw R.p R.k R.n R.E]
    [DockOrientLaws R]
variable (hx : Cup.Thin (S.gd l) (S.overhead l) f)
    {x : X (baseAlg R.k)} {b : Badge S (baseAlg R.k)}
    (e : b.low l = f.app x) {c : ECy X (S.overhead l)}

include hx e

lemma flare (t : S.tablet f b c) : S.wingMoment f x c = 1 := by
  obtain ⟨_,w,ew,a,hw,q,v,h,d,ed,z,hz,j⟩ := t
  let r := pb.isPullback (S.forget h) f
  have hy := course_thin (River.forget h) (S.forgetMap h) r hx
  let y : pb (S.forget h) f (baseAlg R.k) :=
    ⟨(b.low _,x),(b.forget_low h).trans e⟩
  have ql := (S.cruise_lease v.safe hw v.fits).1
  have qp : PQPProper d := pqpp_finite_through ql (thin_pqp hy) (pb.fst ..)
    (by rw [ed]; exact (S.shore_finite v.safe hw).pb_snd _)
  let I := Badge.Dots q.t v.fits w b
  have : Finite I := Badge.dots_finite v.safe hw v.fits b
  let := Fintype.ofFinite I
  have : Nonempty I := ⟨b.stamper _ v.fits () ew, rfl⟩
  have rg : Set.range (fun i : I => i.val) = {z | d.app z = y} := by
    have := hy.closed.mono
    ext u
    simp only [Set.mem_ofPred_eq]
    rw [← (app_injective (pb.fst (S.forget h) f)).eq_iff, ← comp_app, ed]
    constructor
    · rintro ⟨i,rfl⟩
      exact i.property.symm
    · exact fun p => ⟨⟨u,p.symm⟩,rfl⟩
  have s := glint_push hy ql qp y _ Subtype.val_injective rg z
  rw [j, glint_scale, glint_rise hx r, ed] at s
  unfold wingMoment at s
  simp_rw [hz] at s
  have k (i : I) := stamp_degree v.safe hw v.fits i.val
  replace s := s.trans (show _ = ∑ _i : I, (1 : ℚ) from Finset.sum_congr rfl (fun i _ => k i))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at s
  change (Nat.card I : ℚ) * _ = _ at s
  rw [Nat.card_eq_fintype_card] at s
  exact mul_left_cancel₀ (by positivity) s

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
