module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Basin
public import OAI.NumberTheory.Langlands.AG.OpenNormalization
public import OAI.NumberTheory.Langlands.AG.RelAmple.ChartedComp
import OAI.NumberTheory.Langlands.AG.PQPProper.Proper

/-!
# Wash and composition
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open _root_.CategoryTheory AG Space Job

variable {G : Ground}

variable [ChartedAPI G.k] [AmpleAPI] {X : Job G} {Y : X.Lift} {Z : Y.job.Lift}

lemma wash [ChartedNormalizationAPI G.k] : Wash G := by
  intro X x Y y
  have o : IsOpen X.nz := (X.param.sec.isClosed_zeroSet (QC.Line.one X.space).isLine.isBundle).isOpen_compl
  obtain ⟨W,g,c,n,i,p,h,d⟩ := y.iso.normalizePreimage y.charted x.normal o
  let Z : Y.job.Lift := ⟨_,g⟩
  rw [← Y.nz, ← Z.nz] at d
  obtain ⟨L,a⟩ := y.ample
  have z : (Y.trans Z).Noble :=
    ⟨⟨c,n,d⟩,p.comp y.proper,h.comp y.iso,
      L.pull (GD.fromDiscrete _ _) Z.away,a.pull i.affine.quasiAffine⟩
  refine ⟨_,g,⟨z,rfl,?_⟩,i⟩
  rw [← Y.nz] at h
  intro V v f b
  exact (i.exists_lift h (by rw [Y.nz]; exact o.preimage (continuous_ptMap _))
    v.normal (v.dense.mono (Job.away_nz b))).exists

omit [AmpleAPI] in
private lemma powered {k : Type} [CommRing k] {W : Space k} {H : GD W} {t : Parameter H}
    (L : VLine t) {n : ℤ} (h : 0 < n) :
    ∃ M : VLine t, M.line.val = L.line.val.pow n := by
  have (m : ℕ) : ∃ M : VLine t, M.line.val = L.line.val.pow (m+1) := by
    induction m with
    | zero => exact ⟨L,L.line.val.pow_one.symm⟩
    | succ m ih =>
      obtain ⟨M,e⟩ := ih
      rw [show (m.succ : ℤ) + 1 = m + 2 by omega, QC.Line.pow_succ_succ,← e]
      exact ⟨M.mul L,rfl⟩
  rw [show n = ((n-1).toNat : ℤ) + 1 by omega]
  exact this _

lemma paste_noble [AmpleDescent] (x : X.Clean) (y : Y.Noble) (z : Z.Noble) :
    (Y.trans Z).Noble := by
  have iz := z.iso
  rw [Y.nz] at iz
  refine ⟨z.toClean,z.proper.comp y.proper,iz.comp y.iso,?_⟩
  obtain ⟨L,a⟩ := z.ample
  obtain ⟨N,b⟩ := y.ample
  obtain ⟨n,hn,u⟩ := ((eventually_gt_atTop 0).and
    (a.eventually_comp_charted b x.charted)).exists
  obtain ⟨M,e⟩ := powered (N.pull (GD.fromDiscrete _ _) Z.away) hn
  refine ⟨L.mul M,?_⟩
  change RelAmple _ (L.line.val.mul M.line.val)
  rw [e]
  exact u

lemma cut_noble (x : X.Clean) (y : Y.Noble) (z : (Y.trans Z).Noble) : Z.Noble := by
  have s := y.proper.separated
  obtain ⟨L,a⟩ := z.ample
  refine ⟨z.toClean, PQPProper.of_comp z.charted y.charted x.charted z.proper s,
    ?_,L,a.of_comp s⟩
  rw [Y.nz]
  exact IsoAbove.of_comp z.iso y.iso

lemma proveLiftAPI [AmpleDescent] (w : Wash G) : LiftAPI G where
  root {X} x := ⟨x, PQPProper.of_isIso (𝟙 _), IsoAbove.of_isIso (𝟙 _) _,
    VLine.one _, (IntegralMap.of_isIso (𝟙 X.space)).affine.quasiAffine.relAmple_one⟩
  trans y x z := paste_noble x y z
  pull y x x' _ a := pond_pull x x' y.modest a w
  unique y _ u _ a _ _ s t := y.grip.unique (thin u) a s t

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed
