module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Onyx
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Galena

import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
Pencil identity.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

open Langlands

variable {R : Roster} {S : Shape R} {l m n : ℕ} [NeZero l] [NeZero n]
variable (h : S.Fits m n) (g : (l : ℕ∞) ≤ m)
variable {X Y U V : Space R.k} {f : X ⟶ S.atlas l}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

variable [ChartDimAPI R.k] [S.River] [S.Tidy] [S.Hall]

variable [ChartChow R.k] [ECyAPI R.k] [CycleAPI R.k] [FlatAPI R.k]
    [EulerAPI R.k] [CarrierAPI R.k] [ChartNormalization R.k]

open Cup

lemma pearl
    {P : Space R.k} (hp : PerfectQP P) (pp : PQPProper (toPt P))
    {H : GD X} (hx : Cup.Stage (S.gd l) H f) (dx : DimLE X (S.overhead l + 1))
    (j : X ⟶ P) (hj : H.src ≫ j = H.tgt ≫ j) (cc : ClosedImm (prod.lift f j))
    (L : QC P) (rL : L.HasRank 1)
    (x : ECy X (S.overhead l + 1)) :
    ∃ k : ℝ, ∀ s : L.Sec, ∀ (Y : Space R.k) (i : Y ⟶ X),
      Degree.Fiber (S.gd l) (S.overhead l) f (s.pull j) i →
      (opal h g).mass (i ≫ f) (ECy.cap (eulerAt (s.pull j) i) (S.overhead l) x) = k := by

  obtain ⟨U,a,u,c⟩ : ∃ U : Space R.k, ∃ a, ∃ u : U ⟶ X,
      IsPullback a u (S.forget (g.trans h.le)) f := ⟨_,_,_,pb.isPullback ..⟩
  obtain ⟨Z,p,j',b,hz,pr,t,e⟩ := onyx h g hp pp hx j hj cc c
  have cl := River.forget (S:=S) (g.trans h.le)
  have cr := River.bridge h
  have du : DimLE U (S.overhead n + 1) :=
    ((cl.base c).dim hx.charted (by omega)).mpr dx
  have dz : DimLE Z ((R.jetDimens m : ℤ) + 1) :=
    ((cr.base t).dim hz (by omega)).mp du
  obtain ⟨z,w⟩ := ((cr.base t).cap_bij hz dz (m:=S.overhead n + 1) (by omega)).2
    (ECy.cap ((S.forgetOp _).base c) _ x)
  have ht := hall_PQP (S:=S) m
  have pq := pr.rep (.id_horiz _) ht
  have := pq.good
  refine ⟨S.trimIntegral m (push p ((chern ((QC.pull j').obj L) 1).eval (ECy.eval (𝟙 _) z))), ?_⟩
  intro s Y i hi
  obtain ⟨V,ii,v,sq⟩ : ∃ V : Space R.k, ∃ ii, ∃ v : V ⟶ Y, IsPullback ii v u i :=
    ⟨_,_,_,pb.isPullback ..⟩
  have cv := cl.stays (sq.paste_horiz c) hi.thin.charted
  have dv := (cl.dim_aboard (sq.paste_horiz c) hi.thin.charted).mpr hi.thin.dim

  have ci := ChartedAPI.closed_base hi.closed sq.flip
  have ri : Set.range (ptMap ii) = ptMap b ⁻¹' (s.pull j').zeroSet := by
    rw [sq.range_ptMap, hi.range, ← QC.Sec.zeroSet_pull, ← QC.Sec.zeroSet_pull]
    change (s.pull (u ≫ j)).zeroSet = (s.pull (b ≫ j')).zeroSet
    rw [e]

  obtain ⟨D,i',v',sq',cd,ci',ri'⟩ : ∃ (D : Space R.k) (i' : D ⟶ Z) (v' : V ⟶ D),
      IsPullback ii v' b i' ∧ Charted D ∧ ClosedImm i' ∧
        Set.range (ptMap i') = (s.pull j').zeroSet := by
    have hc := (s.pull j').isClosed_zeroSet (rL.pull j').isBundle
    have cd := hz.red hc.isLocallyClosed
    have m := hz.red_closed hc
    obtain ⟨v',ev⟩ := cv.reduced.exists_red_lift (ii ≫ b)
      (show _ ⊆ (s.pull j').zeroSet from by
        rintro _ ⟨x,rfl⟩
        rw [ptMap_comp]
        exact ri.subset ⟨_,rfl⟩)
    exact ⟨_,_,v', cirrus v' ev.symm ci m (by rw [range_red,ri])
      ((cr.base t).stays (pb.isPullback ..) cd).reduced, cd,m,range_red _⟩
  have dd := (cr.dim_aboard (sq'.paste_horiz t) cd).mp dv
  rw [opal_at h g hi.thin (sq.paste_horiz c),
    cl.galena_cross c sq (rL.pull j) _ hx.charted dx hi.thin.charted hi.thin.dim hi.closed
      hi.range.symm.subset, ← w]

  have eq : eulerAt ((s.pull j).pull u) ii = eulerAt ((s.pull j').pull b) ii :=
    congrArg (fun v => eulerAt (s.pull v) ii) e.symm
  have proper := PQPProper.of_closedImm cd hz ci'
  rw [eq, ← cr.galena_cross t sq' (rL.pull j') _ hz dz cd dd ci' ri'.symm.subset,
    Pension.cap (gratuity_ok h g hi.thin (sq.paste_horiz c)) (sq'.paste_horiz t)
      cd dd (proper.comp pr),
    ECy.push_comp proper pr]
  simp only [trimProbe, LinearMap.comp_apply, ECy.eval_push pr ht.chart (.id_horiz _),
    galena (rL.pull j') _ pq cd dd ci' ri'.symm.subset]
  rfl

lemma opal_valid [MeadowQP R.toGround]
    (r : ProjMap (ProjLine.π (pt R.k)))
    (fresh : (S.gd l).Fresh)
    (pos : ∀ ⦃Y : Space R.k⦄ ⦃j : Y ⟶ S.atlas l⦄, Cup.Thin (S.gd l) (S.overhead l) j →
      ∀ ⦃z : ECy Y (S.overhead l)⦄, z.Effective → 0 ≤ (opal h g).mass j z) :
    (opal h g).Valid where
  charted := flightPQP.charted
  fresh := fresh
  nonneg hx _ hz := pos hx hz
  push hx _ hg hy := opal_push h g hx hg hy
  pencil := by
    intro p _ _ _ X Y Y' f H hx dx _ q he hc j j' hi hj x
    -- as in ../../../AG/Cup/Degree/Spin
    have t := PerfectQP.pt p (k:=R.k)
    have := t.charted.isPerfect p
    have pp := (r.pqpProper p).comp (.of_isIso (perfection.proj p _))
    obtain ⟨_,pay⟩ := pearl h g (pp.rep (.id_horiz _) t) pp hx dx q he hc _
      ((ProjLine.O1 _).isLine.pull (perfection.proj p _)) x
    exact (pay ((ProjLine.coord _ 0).pull _) _ _ hi).trans
      (pay ((ProjLine.coord _ 1).pull _) _ _ hj).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
