module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Negative
public import OAI.NumberTheory.Langlands.MixedProof
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Op.PoincareSweep
import OAI.NumberTheory.Langlands.LatticeModifications.Actor
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple

/-!
# Smaller negative law
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {L Y D A : Space k} {p : D ⟶ A} {a : A ⟶ L} {q : D ⟶ Y}
variable {θ : Op a} {β : Op (prod.lift q (p ≫ a))}
variable {d e : ℤ} (h : θ.Strong d) (b : β.Calibrated e) (y : BRep Y.toPt)
variable {Z D' : Space k} {g : Z ⟶ Y} {r : D' ⟶ D} {q' : D' ⟶ Z}

include h b y

-- As the final part of poincare_sweep.
lemma poincare_cut {p' : D' ⟶ A} {β' : Op (prod.lift q' (p' ≫ a))}
    (b' : β'.Calibrated e) (hg : BRep g) (eq : r ≫ p = p')
    (t : IsPullback r (prod.lift q' (p' ≫ a)) (prod.lift q (p ≫ a))
      (prod.map g (𝟙 L)))
    (eb : β.base t = β') (t' : IsPullback q' r g q) (dir : Op g) (x : Op Y.toPt) :
    poincare θ β' (x.thenAs dir rfl) = (poincare θ β x).thenAs (dir.base t') eq := by
  have z : BRep Z.toPt := hg.comp y
  have hp := poincare_rep h b y
  have er : r ≫ p ≫ a = p' ≫ a := by rw [← Category.assoc, eq]
  apply h.injective (poincare_rep h b' z) rfl
  dsimp only
  have cart : IsPullback (prod.fst (X := Z)) (prod.map g (𝟙 L)) g prod.fst :=
    .of_bot (prod.isPullback ..) rfl (prod.isPullback ..)
  have hz : (dir.base cart).base t.flip = dir.base t' := by rw [base_base]; rfl
  erw [poincare_rule h b' z,
    thenAs_base _ _ y hg (prod.isPullback Y L) cart rfl,
    ← assoc _ _ _ h.rep hp (hg.base t') rfl er eq rfl,
    poincare_rule h b y,
    ← hz,
    assoc _ _ _ (y.base (prod.isPullback Y L)) b.rep ((hg.base cart).base t.flip)
      rfl er t.w rfl,
    ← interchange β _ b.rep (hg.base cart) t t.w rfl, eb]
  exact assoc _ _ _ (y.base (prod.isPullback Y L)) (hg.base cart) b'.rep _ _ _ _

end OAI.NumberTheory.Langlands.AG.Op


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable (L : SlotLevel (S.profile i).word) {T : Space R.k} (f : T ⟶ Packet S i L.a)

omit [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] in
lemma insert_pb {T' : Space R.k} (g : T' ⟶ T) :
    IsPullback (insertN L f g) (spanN L (g ≫ f))
      (spanN L f) (prod.map g (𝟙 _)) := by
  exact IsPullback.of_right (by exact span_pb L _) (by rfl) (span_pb L f)

variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]

variable [BranchExcisionAPI R.k] [CycleAPI R.k] [Good (pt R.k)]
  [RatBoundAPI R.k] [ChowPointAPI R.k] [OpDetectAPI R.k]


private lemma boundN (hs : Speaks L) (tp : BProper T.toPt)
    (hb : Branch (mark L)) :
    ∃ d : ℤ, (ClosedImm f → d = 0) ∧ RelBound DimLE (farN L f) (depth L + d) := by
  by_cases hf : ClosedImm f
  · refine ⟨0, fun _ => rfl, ?_⟩
    have br := (hf.branch.pb_fst (target L)).comp hb
    have h := RelBound.precomp hs.room.rep hs.room.rel (br.rel_zero br.bproper.rep)
    simpa [farN, depth, sub_eq_add_neg, add_comm] using h
  have := tp.rep.source
  obtain ⟨n,hn⟩ := exists_dim_le_nat (CycleAPI.dim_finite T)
  have b : RelBound DimLE T.toPt n := by
    refine RatBoundAPI.bound tp.rep fun _ _ x v s => ?_
    have e : x = 𝟙 _ := Subsingleton.elim ..
    subst x
    have := s.isIso_fst_of_isIso
    rw [DimLE, dimBound_natCast]
    exact (dim_le_of_inducing (proper_pt (BProper.iso v)).isInducing).trans hn
  have c := hs.calibrated.base f (span_pb L f)
  let m : ℤ := n + -(-(jetDim R.n R.E L.l : ℤ))
  refine ⟨m - depth L, fun h => (hf h).elim, ?_⟩
  rw [show depth L + (m - depth L) = m by ring]
  exact RelBound.precomp (tp.rep.base (prod.isPullback ..))
    (b.base (prod.isPullback ..)) c.rel

private lemma framedN (hs : Speaks L) (tp : BProper T.toPt)
    (hb : Branch (mark L)) (hp : BProper (narrow L f)) :
    ∃ d : ℤ, (ClosedImm f → d = 0) ∧ Framed (farN L f) (depth L + d) := by
  obtain ⟨d,r,h⟩ := boundN L f hs tp hb
  refine ⟨d,r,hp.rep.comp hs.room.rep,h, fun l => ?_⟩
  · refine ⟨max l L.s, le_max_left .., ⟨?_⟩⟩
    have e : (L.s : ℕ∞) ≤ ((max l L.s : ℕ) : ℕ∞) := by exact_mod_cast le_max_right ..
    exact ((uBranch.pieceAction R.p R.k R.σ L.range (L.room.mono le_rfl e)).rightConst _).cable
      (q := target L) (fun _ _ _ => rfl) f

variable [Panorama R.p R.k R.n R.E]

theorem negative (fp : BProper f) (pk : Packs R) (hs : Speaks L)
    (hb : Branch (mark L)) : Negative L f := by
  have room := hs.room
  have yp := pk.proper S i L.a
  have tp : BProper T.toPt := fp.comp yp
  have hp : BProper (narrow L f) :=
    (fp.base (pb.isPullback ..).flip).comp hb.bproper
  have c := hs.calibrated.base f (span_pb L f)
  have iso := Op.gradedIso_poincare room c tp.rep
  have dg (x : Op T.toPt) (j : ℤ) :
      x.HasDegree (j - S.dim) ↔ (readN L f x).HasDegree j := by
    have := iso.degree x (j - S.dim)
    ring_nf at this ⊢
    exact this.symm
  have ex (x : Op T.toPt) (y : Bundle S i L.a) :
      assemble y = x.post f rfl ↔ interpret L y = (readN L f x).post (entrance L f) rfl := by
    rw [← (Op.gradedIso_poincare room hs.calibrated yp.rep).bijective.injective.eq_iff,
      Op.poincare_post room hs.calibrated yp.rep c fp rfl (span_pb L f) rfl]
    have e : Op.poincare (roomOrient L) (spanOrient L) (assemble y) = interpret L y := by
      apply room.cancel hb.bproper.rep rfl
      rw [hs.rule]
      exact Op.poincare_rule room hs.calibrated yp.rep _
    rw [e]
    rfl
  refine ⟨tp,hp,fun hf => (hf.branch.pb_fst (target L)).comp hb,
    c,Op.poincare_rule room c tp.rep,iso.bijective,dg,ex,?_,?_,?_,?_,?_⟩
  · intro x
    simp only [ex]
    exact hs.bijective.existsUnique _
  · intro x y e j hx
    rw [hs.order, (ex ..).mp e]
    exact ((dg ..).mp hx).post _
  · intro T' g hg x
    exact Op.poincare_post room c tp.rep (hs.calibrated.base (g ≫ f) (span_pb L _))
      hg rfl (insert_pb L f _) (Op.base_base ..) x
  · intro T' g hg y x
    exact Op.poincare_cut room c tp.rep (hs.calibrated.base (g ≫ f) (span_pb L _))
      hg rfl (insert_pb L f _) (Op.base_base ..) (insert_sq ..) y x
  · obtain ⟨w,r,fr⟩ := framedN L f hs tp hb hp
    refine ⟨w,r,?_⟩
    intro D N hi t h
    obtain ⟨hg,hb'⟩ := fr.reading D hi h
    refine ⟨hg, ?_⟩
    intro _ _ b d j hj
    let m : Op T.toPt → Op (farN L f) := fun x => (roomOrient L).thenAs (readN L f x) rfl
    have hr := hp.rep
    have H : (roomOrient L).Strong (-(depth L : ℤ)) := by
      simpa [depth,sub_eq_add_neg,add_comm] using room
    have mj : Set.BijOn m {x | x.HasDegree (j - S.dim)} {o | o.HasDegree (-depth L+j)} := by
      have hm : Function.Bijective m := (H.bijective hr rfl).comp iso.bijective
      refine ⟨?_,hm.injective.injOn,?_⟩
      · exact fun x hx => H.degree.thenAs ((dg x j).mp hx) rfl
      · intro y hy
        obtain ⟨x,rfl⟩ := hm.surjective y
        refine ⟨x,(dg x j).mpr ?_,rfl⟩
        change (m x).HasDegree _ at hy
        simpa using H.reflect_degree hr hy
    rw [show D.m + ↑(depth L) - j = D.m - (-depth L+j) by ring]
    exact (hb' d (-depth L+j) (by omega)).comp mj

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
