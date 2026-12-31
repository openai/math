module

public import OAI.NumberTheory.Langlands.LatticeModifications.LoftOrientation
import OAI.NumberTheory.Langlands.AG.Op.Homotopy.CalibratedCancel

/-! Base change and calibration via stabilization. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space
noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
  {w v : List (Step n E)} {X Y : Space k}

variable {f : X ⟶ marked p k σ w} {g : Y ⟶ marked p k σ v}
  [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]
  {a b t l u : ℕ}
  (r : MarkRange w a t l) (hf : marked.MapsBounded f a)
  (r' : MarkRange v b t l) (hg : marked.MapsBounded g b)
  (s : (l : ℕ∞) + a + a ≤ u) (e : (t : ℕ∞) ≤ u)
  [JetHomotopy p k n E]

lemma joist_homotopy (h : 0 < t) :
    (joist f l e).Homotopy (jetDim n E t - jetDim n E u : ℤ) :=
  (JetHomotopy.lower h e).base _

variable [Finite E]

lemma rafter_homotopy :
    (rafter r hf s e).Homotopy (jetDim n E t - jetDim n E u : ℤ) :=
  (JetHomotopy.lower (Nat.cast_pos.mp r.pos) e).base _

lemma floor_rule (rep : BRep (portal t l f)) :
    (floor r hf s e).thenAs (joist ..) rfl = roof r hf s e := by
  have h := joist_homotopy (f := f) (l := l) e (Nat.cast_pos.mp r.pos)

  exact h.bijective.rdivide_then rep h.rep rfl _

variable [JetOrientationLaws p k n E]
  [MarkerOrientation p k n E] [LoftLaw p k n E]
include r hf

lemma calibrated [JetCalibration p k n E] [GradeLaw (Space k)]
    (rep : BRep (portal t l f)) :
    (orient t l f).Calibrated (-(jetDim n E l : ℤ)) := by
  rw [LoftLaw.formula r hf]
  apply (joist_homotopy (level_le r) (Nat.cast_pos.mp r.pos)).calibrated_cancel rep (w := rfl)
  rw [floor_rule _ _ _ _ rep]
  exact (jetContext.calibrated (Nat.cast_pos.mp (r.pos.trans_le r.le)) _).thenAs
    (rafter_homotopy ..) _

include r' hg
lemma orient_base
    (rep : BRep (portal t l g))
    (q : X ⟶ Y) (last : q ≫ finish g = finish f)
    (i : over t l f ⟶ over t l g)
    (ic : i ≫ clasp .. = clasp ..)
    (ik : i ≫ tagKey .. = tagKey ..)
    (sq : IsPullback i (portal ..) (portal ..) (prod.map q (𝟙 _))) :
    (orient t l g).base sq = orient t l f := by
  let h := level_le r
  let k₀ := pb.isPullback (isoJet.lower h) (tagKey _ l f)
  let k₁ := pb.isPullback (isoJet.lower h) (tagKey _ l g)
  obtain ⟨m,ms,mk⟩ := map_pb k₀ k₁ ik
  have last' : prod.map q (𝟙 (latSpace p k n E)) ≫ prod.fst ≫ finish g =
      prod.fst ≫ finish f := by rw [← last]; rfl
  have sec : prod.map q (𝟙 (latSpace p k n E)) ≫ prod.snd = prod.snd := rfl
  let u := isoBundle.map l _ sec last'
  have P := isoBundle.isPullback_map l _ sec last'
  have j : u ≫ isoBundle.jet .. = isoBundle.jet .. := rfl
  let s := ms.paste_vert sq
  have t : IsPullback m (pane r hf (stage_le r) h) (pane r' hg (stage_le r') h) u := by
    refine .of_bot (by rw [pane_base,pane_base]; exact s) ?_ P
    refine isoBundle.hom_ext ?_ ?_
    · rw [Category.assoc,Category.assoc,P.w,pane_base,pane_base_assoc]
      exact s.w.trans (Category.assoc ..)
    · rw [Category.assoc,Category.assoc,j,pane_jet,pane_jet]
      have C : m ≫ pb.snd .. ≫ clasp .. = pb.snd .. ≫ clasp .. := by
        rw [ms.w_assoc,ic]
      refine Space.hom_ext fun _ z => ?_
      have b := balance r' hg (stage_le r') h (m.app z)
      have c := congrArg (fun v => v.app z) C
      have d := congrArg (fun v => v.app z) mk
      rw [Space.comp_app]
      refine oak.Balance.unique ?_ (balance r hf (stage_le r) h z)
      change (clasp ..).app _ = (clasp ..).app z.val.2 at c
      change _ = z.val.1 at d
      rwa [←c,←d]
  have H := joist_homotopy (f := g) (l := l) h (Nat.cast_pos.mp r.pos)
  have qj :
      prod.map q (𝟙 (latSpace p k _ E)) ≫ prod.lift prod.snd (prod.fst ≫ finish g) =
        prod.lift prod.snd (prod.fst ≫ finish f) := prod.hom_ext sec last'
  rw [LoftLaw.formula r hf,LoftLaw.formula r' hg]
  unfold floor roof
  rw [H.bijective.rdivide_base rep H.rep sq ms rfl s,
    Op.thenAs_base _ _ ((JetOrientationLaws.strong _).base (isoBundle.isPullback ..)).rep
      (rafter_homotopy ..).rep P t (pane_base ..)]
  simp only [isoBundle.orient,rafter,joist,Op.base_base,mk,qj,ik]
  rfl

end
end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
