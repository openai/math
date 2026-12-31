module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit.Log
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtResult
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-!
# The voyage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit

open AG Space _root_.CategoryTheory GD DirSpace Filter MeasureTheory

variable {R : Roster} {S : Shape R}

lemma hasWind [Grass.API] (S : Shape R) : Nonempty (Wind S) := by
  have := Fan.sail_anchor S
  have := (S.atlas_affine 1).scheme
  have := IsScheme.of_pullback S.treeDown_pb
  have : IsPerfect R.p S.sailSpace := by unfold Shape.sailSpace; infer_instance
  have : IsScheme S.sailSpace := by unfold Shape.sailSpace; infer_instance
  obtain ⟨w, ew⟩ := (DirSpace.action S.shoots).exists_lift_perfect
    (g := prod.fst) S.showTree_pe rfl
  exact ⟨⟨w,ew⟩⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

abbrev Wind.skiff (W : Wind S) : S.Pontoon :=
  ⟨cargo S, W.act⟩

variable [ChernAPI R.k]

def frigate (g : S.Panel → ℝ) : S.Vessel where
  deck := DirSpace
  proj := π
  fee E := ∑ i, g i • p E i
  base e := by
    refine ⟨_, (reindex_pb e).flip, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
    exact congrArg (g i • ·) (RA.pull_c1_iso _ (reindexIso e i))
  act := DirSpace.action
  bill E := ∑ i, g i • EPicR.cls (eO1 E i)
  stain E := by
    simp only [map_sum, map_smul, EPicR.cls, stain_cls]; rfl
  move e := by
    refine ⟨_, (reindex_pb _).flip, eMotion e, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul]
    exact congrArg (g i • ·) (linePull_iso _ (sparkIso e i))

lemma fits (W : Wind S) (g) :
    (frigate g).Fits (K := W.skiff) S.sailProj (W.axes g) :=
  ⟨S.shoots, fun _ => Iso.refl _, S.treeDown, S.treeDown_pb.flip,
    S.showTree, W.agrees, rfl, rfl⟩

variable [ProjChowAPI R.k]
  [Good (pt R.k)] [FlatCyclesAPI R.k] [ChowModelAPI R.k]

omit [ChernAPI R.k] in
lemma mold (S : Shape R) : (cargo S).Mold R.p S.sailProj :=
  Payload.polished_mold R.p (bsmooth S.sail_rank).flat

variable [Grass.API]
  [ChartChow R.k] [ChartedAPI R.k] [ChartChowAPI R.k] [ChartNormalization R.k]

omit [ChernAPI R.k] in
lemma valid (S : Shape R) : (cargo S).Valid := by
  have := Fan.sail_anchor S
  exact Payload.polished_valid R.p (mold S).flat
    (bproper fun i => (S.sail_rank i).isBundle)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit
open AG Space _root_.CategoryTheory GD DirSpace Filter

/-! ## Tiling -/

section
variable {k : Type} [CommRing k] {X : Space k}
variable [AmpleAPI]

private lemma cord (ι : Type) [fi : Finite ι] {Y : ι → Space k} (f : ∀ i, Y i ⟶ X)
    {L : ∀ i, QC.Line (Y i)} (a : ∀ i, RelAmple (f i) (L i))
    (D : AddSubgroup (Pic (wide f)))
    (d : ∀ i, Pic.pull (wide.proj f i) (L i).cls ∈ D) :
    ∃ M : QC.Line (wide f), M.cls ∈ D ∧ RelAmple (wide.π f) M := by
  induction ι, fi using wide.induction with
  | empty =>
    exact ⟨QC.Line.one _, by rw [QC.Line.cls_one]; exact D.zero_mem,
      (Affine.of_isIso _).quasiAffine.relAmple_one⟩
  | step ι ih =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨M,h,b⟩ := ih i (fun j => f j) (fun j => a j)
      (D.comap (Pic.pull (wide.tail f i))) (by
        intro j
        apply AddSubgroup.mem_comap.mpr
        rw [← Pic.pull_comp]
        exact d _)
    have r := AmpleAPI.rel_pb_mul (a i) b (wide.isPullback f i)
    rw [wide.proj_over] at r
    refine ⟨_, ?_, r⟩
    rw [QC.Line.cls_mul, ← Pic.pull_cls, ← Pic.pull_cls]
    exact D.add_mem (d i) h

end

variable {R : Roster} {S : Shape R}

variable [AmpleAPI] [Grass.API]

lemma Wind.big (W : Wind S) {Y : Space R.k} {f : Y ⟶ S.atlas 1} {H : GD Y}
    (U : H.Map (S.gd 1) f) :
    ∃ L : ELine (W.act.whisker U).gd, RelAmple prod.fst L.val := by
  let r := W.act.whisker U
  let D : AddSubgroup (Pic (DirSpace S.sailForms)) :=
    (EPic.forget r.gd).range.comap (Pic.pull (prod.snd (X := Y) ≫ S.sailProj))
  obtain ⟨M,d,b⟩ := cord S.Panel (fun i => Grass.π (S.sailForms i) 1)
    (fun i => ProjB.relAmple_O1 (S.sail_rank i).isBundle.isFinite) D (by
      intro i
      apply AddSubgroup.mem_comap.mpr
      let K := (eO1 S.shoots i).pull ((W.act.equivariant_whisker U).map.trans W.agrees.map)
      exact ⟨K.cls, by rw [EPic.forget_cls, Pic.pull_cls, Pic.pull_cls]; rfl⟩)
  obtain ⟨l, hl⟩ := AddSubgroup.mem_comap.mp d
  refine ⟨l.rep, ?_⟩
  have : IsScheme (wide fun i => Grass.π (S.sailForms i) 1) := Fan.sail_anchor S
  have h : RelAmple S.sailSpace.toPt (M.pull S.sailProj) :=
    b.pull (perfection.affine_proj R.p _).quasiAffine
  exact AmpleAPI.rel_of_iso (h.base (prod.isPullback Y _).flip)
    ((QC.Line.cls_eq_iff _ _).mp (by
      rw [← EPic.forget_cls, EPic.cls_rep, hl, Pic.pull_comp, Pic.pull_cls, Pic.pull_cls])).some

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [ChartChow R.k] [Good (pt R.k)]
variable [ProjChowAPI R.k] [FlatCyclesAPI R.k] [ChernAPI R.k] [ChowModelAPI R.k]
  [ChartDimAPI R.k] [ChartChowAPI R.k] [ChartNormalization R.k]
  [ChainOrientation R.p R.k R.n R.E]
  [S.Veranda] [PierAPI R] [S.SkinAPI] [TileAPI R.k] [S.BatanLaw]

lemma voyage
    (t : ∀ᶠ l : ℕ in atTop, (S.gd l).Tiled)
    (rk : S.RankOne) (pos : ∀ i, 0 < S.panelDim i) : Voyage S := by
  obtain ⟨B⟩ := Shape.BatanLaw.exists_batan rk
  refine ⟨S.sail_rank, (mold S).flat, (mold S).be, valid S, hasWind S, ?_⟩
  let x (u : S.Panel → ℝ) := ∑ i, S.signed u i • B.X i
  let deg := RA.area S.arenaOrient
  refine ⟨(fun u => Vol.integrand (S.dim + extra S)
      (deg ∘ₗ RA.integral (flatOp (π B.E))) (RA.pull (π B.E) (x u)) (p B.E)), ?_, ?_⟩
  · constructor
    · intro u
      apply Vol.continuous_integrand
    intro ι _ c e idx u v hv j hj
    exact (volume_eq_seriesCap B.rank pos S.dim deg (x u) hv hj).trans
      (B.seriesCap c e idx (S.signed u) v j)
  filter_upwards [t, eventually_ge_atTop (1 + S.buffer)] with l T h
  have hl : S.Fits 1 l := ⟨zero_lt_one, by unfold Shape.throttle; exact_mod_cast h⟩
  have : NeZero l := ⟨by omega⟩
  refine ⟨hl.le, fun W => ?_⟩
  have tiles : W.skiff.Tiles := by
    intro _ _ _ U r b
    obtain ⟨L,ha⟩ := W.big U
    exact r.pair b _ (valid S).pqp.charted L ha
  obtain ⟨u,v⟩ := tiles _ T (Shape.Veranda.tileBase l)
  refine ⟨W.skiff.pier_valid _, u, v, ?_⟩
  funext w g
  exact (Fan.Skysail.bareReturn hl B w (V := frigate g)
    (valid S) (mold S) (fits W g)
    (bsmooth B.rank).flat (bproper fun i => (B.rank i).isBundle)).nominal
      (valid S) tiles T

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit
