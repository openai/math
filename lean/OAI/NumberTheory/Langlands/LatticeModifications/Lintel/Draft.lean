module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Water
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Both

import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# The top open of a booth, and its grade
-/

@[expose] public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space Wall

lemma generic_open (G : Ground) : IsOpen G.generic := by
  rw [Ground.generic_eq]
  exact (G.coordinate.isClosed_zeroSet (QC.Line.one _).isLine.isBundle).isOpen_compl

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {p : Pocket O c}
  {M : Farm O} {f : M.space ⟶ O.space} {y : O.space (baseAlg R.k)} {m : ℤ}

namespace Booth

open Langlands

variable {B : Booth M p}

abbrev pass (B : Booth M p) := ptMap B.time ⁻¹' R.generic

lemma Fit.proj_pass (h : B.Fit f) (hf : LiesOver M f m) :
    ptMap B.proj ⁻¹' p.pass = B.pass := by
  unfold pass Pocket.pass Layer.generic
  rw [← Set.preimage_comp, ← ptMap_comp', ← Set.preimage_comp, ← ptMap_comp',
    ← h.pb.w, Category.assoc, hf.time]
  rfl

variable [ChartDimAPI R.k]

lemma Fit.chartU (h : B.Fit f) (hp : p.Fit y) (hf : LiesOver M f m) :
    PQPChart B.showM :=
  hp.chart.base hf.proper.rep h.ambient

omit [ChartDimAPI R.k] in
lemma Fit.pqp (h : B.Fit f) (hp : p.Fit y) (hf : LiesOver M f m) :
    PerfectQP B.P :=
  hf.proper.rep h.pb hp.tChart.domain

variable [MeadowQP R.toGround]

lemma patch (b : PerfectQP B.P) {n : ℕ} (sh : B.Short n) {U} (i : U ⟶ B.P)
    (op : OpenImm i) (e : B.pass ⊆ Set.range (ptMap i))
    {t} (ot : IsOpen t) (u : Draft U (n + 1) (ptMap i ⁻¹' t)) :
    Draft B.P (n + 1) t := by
  have s := pb.isPullback B.time R.origin
  refine Draft.patch (j := pb.fst B.time R.origin) ot op b u
    (b.charted.pullback (PerfectQP.pt _).charted lineQP.charted s)
    sh (by omega) (fun x => ?_)
  rw [s.range_ptMap]
  exact or_iff_not_imp_right.mpr (fun n => e n)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] [ChartTopAPI R.k]
  [FlatAPI R.k] [R.Basis] [QPFlatAPI R.k]
  [Slick R.k] [ChowPointAPI R.k] [RunAPI S]
  [Good B.U]

lemma Fit.rushing (hc : OpenImm c.inc) (ho : c.Oriented) (hf : LiesOver M f m)
    (hp : p.Fit y) (h : B.Fit f) (sh : B.Short S.dim) {n} {θ : ECy M.space n}
    (hn : n = S.overhead O.level + S.dim + 1)
    (iso : IsoAbove f O.generic) (fl : O.Flows f θ) :
    Draft B.P (S.dim + 1) B.pass ∧ h.slice θ ∈ grade B.P (S.dim + 1) ∧
      push B.proj (h.slice θ) = p.water := by
  have op : IsOpen O.generic := (generic_open _).preimage (continuous_ptMap _)
  have draft : Draft p.T (S.dim + 1) p.pass :=

    ⟨hp.tChart.domain, hp.dim, op.preimage (continuous_ptMap _), hp.hit⟩
  obtain ⟨V, v, hv⟩ := Both.mk_open (iso.base h.ambient) (op.preimage (continuous_ptMap _))
  have s := pb.isPullback v B.cut
  let u := pb.snd v B.cut
  have hu : Both B.proj p.pass u := by
    unfold Pocket.pass Pocket.base
    rw [ptMap_comp', Set.preimage_comp]
    exact hv.base h.square s
  have b := h.pqp hp hf
  have e := h.proj_pass hf
  have patchDraft : Draft B.P (S.dim + 1) B.pass := by
    apply patch b sh u hu.left
    · rw [hu.range_left, e]
    · exact (generic_open _).preimage (continuous_ptMap _)
    · rw [← e, ← Set.preimage_comp, ← ptMap_comp']
      exact draft.localize hu.right
  have := hp.chart.good
  have := hp.tChart.good
  obtain ⟨grade, run⟩ := RunAPI.normalized hc ho hf hp h θ
  rw [show n - S.overhead O.level = S.dim + 1 by omega] at grade
  refine ⟨patchDraft, grade, hu.push_eq b draft.pqp
    ((hf.proper.base h.pb).bproper b.charted draft.pqp.charted) draft.dim draft.hit
    grade hp.grade_water ?_⟩
  have am := h.chartU hp hf
  have ch : PQPChart v := ⟨am.domain.openImm hv.left, hv.left.etale⟩
  have t := s.paste_vert h.square
  refine (run v ch _ u s (flatOp _) ?_).trans ?_
  · rw [fl (v ≫ B.showM) (ch.comp am.etale)]
    · have a := rawQP (S := S) (l := O.level)
      have := a.good
      have c := (Slick.et_bsmooth hp.chart.domain a (hf.layer.etale hp.chart)).flat
      rw [Category.assoc, h.ambient.w, ← Category.assoc,
        Layer.rawClass, Layer.rawClass, Category.assoc (v ≫ _),
        ← flatOp_thenAs c hv.right.bsmooth.flat rfl,
        ← Op.assoc _ _ _ (.of_good _) c.rep hv.right.bsmooth.rep
          (Subsingleton.elim .. : _ = toPt _) (Subsingleton.elim ..),
        Op.thenAs_eval _ _ _ hv.right.bsmooth.rep]
    · rw [Category.assoc, h.ambient.w, ← Category.assoc]
      rintro _ ⟨x, rfl⟩
      rw [ptMap_comp]
      exact hv.range.le ⟨x, rfl⟩
  · rw [Slick.et_flat, ← Op.base_eval, flatOp_base hv.right.bsmooth.flat t]

end Booth
end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
