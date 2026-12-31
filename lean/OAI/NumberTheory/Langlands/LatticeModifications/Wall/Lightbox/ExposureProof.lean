module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Exposure
public import OAI.NumberTheory.Langlands.AG.FocusCut
public import OAI.NumberTheory.Langlands.AG.GD.Acyclic.Acyclic
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
public import OAI.NumberTheory.Langlands.AG.GD.CartAcyclic
public import OAI.NumberTheory.Langlands.AG.ColoringZariski
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Multi
public import OAI.NumberTheory.Langlands.AG.Excision

/-!
# Legend formula on the universal full palette
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

open Classical
private lemma eq_pull {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
    {X Y : Space k} {G : GD X} {H : GD Y} {s : Set X.Pt} {t : Set Y.Pt} {f g}
    (a : GD.Map G H f) (b : GD.Map G H g)
    (p : ptMap f ⁻¹' t = s) (q : ptMap g ⁻¹' t = s)
    (e : f = g) (w : a.arr = b.arr) (x : EO H t) :
    EO.pull a p x = EO.pull b q x := by
  cases e; cases a; cases b; cases w; rfl

private lemma scale_focus {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    [Orientation k] [FlatBasic k] [CycleAPI k] [ChowModelAPI k]
    {X Z : Space k} {f : Z ⟶ X} (w : palette.Wrap f) (rf : BRep f)
    (hc : IsClosed (palette.cap f Unit))
    (x : Op f) (r : A (palette f Unit)) (s : A Z) (e : A.pull w.mark r = s) :
    Op.scale r (w.focus x) = w.focus (Op.capOut s _ x) := by
  have rr := (Carries.of_closed hc).rep
  have rm := Op.rep_pick w.comm rf w.classifier.diagonal
  have pw : BProper w.embark := .of_comp w.classifier.closedImm.bproper rr
  have u : Op.scale r (x.pick w.comm) = (Op.capOut s _ x).pick w.comm := by
    trans Op.capOut s _ (x.pick w.comm)
    · subst s
      exact Op.capIn_eq_capOut rm ..
    · exact (Op.thenAs_pick x s w.comm rf w.classifier.diagonal (.id _) rfl w.comm rfl).symm
  rw [palette.Wrap.focus_apply, Op.scale_post pw rr, u]
  rfl

variable {R : Roster} {S : Shape R} {i : R.I} (L : SlotLevel (S.profile i).word)
section
variable [MarkerAPI R.p R.k R.n R.E]

lemma spine_branch : Branch (L.spine R.p R.k R.σ) := MarkerAPI.piece_branch L.range

lemma mark_branch : Branch (mark L) := (spine_branch L).base (prod.map_fst_pb ..)

variable [ChowBM R.k] [Biv (Space R.k)] [BMLaws (Space R.k)] [CycleAPI R.k]
  [WrapAPI R.k]

theorem shows [Zariski S.auxiliary] [JetAcyclic R.p R.k R.n R.E] : Shows L := by
  have e : 0 < (L.s : ℕ∞) := (L.range.pos.trans_le L.range.le).trans_le L.room.le
  have j := JetAcyclic.acyclic (p := R.p) (k := R.k) (n := R.n) (E := R.E)
    (show 0 < L.s by exact_mod_cast e)
  have c := palette.closed_cap (mark_branch L) Unit
  have : Zariski (Room L) := by unfold Room; infer_instance
  have : Zariski (Gallery L) := palette.zariski (WrapAPI.colorable (mark_branch L)) Unit
  have ac : (galleryAct L).gd.Acyclic := ((j.action _).action _).action _
  exact ⟨mark_branch L, WrapAPI.wrap (mark_branch L), c,
    fun x _ => ac.degree_op (palette.stable_cap _ _) c x,
    ac.bijective_op (palette.stable_cap _ _) c⟩

end

variable [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]

private abbrev crop : Gallery L ⟶ palette (L.spine R.p R.k R.σ) Unit :=
  palette.bank (L.colorable R.p R.k R.σ) (prod.map_fst_pb ..) Unit

private abbrev cropMap :
    (galleryAct L).gd.Map (L.tray R.p R.k R.σ Unit).gd (crop L) :=
  (palette.bank_equivariant (L.colorable R.p R.k R.σ) _ (strip_fst L) _).map

private lemma crop_selected :
    ptMap (crop L) ⁻¹' (L.cape R.p R.k R.σ Unit) = selected L :=
  palette.cap_bank ..

section
variable {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I)

private lemma display_crop :
    display h i ≫ crop (h.height i) = h.pipe i Unit := by
  unfold display crop Eon.Valid.pipe
  apply palette.hom_ext_picked
  · erw [Category.assoc, palette.bank_proj, ← Category.assoc,
        palette.bank_proj, palette.bank_proj]
    rfl
  · intro A _ x z d
    erw [Space.comp_app, palette.picked_bank, palette.picked_bank]
    simp only [palette.picked_bank]
    constructor
    · rintro ⟨_,⟨y,p,rfl⟩,rfl⟩
      exact ⟨y,p,rfl⟩
    · rintro ⟨y,p,rfl⟩
      exact ⟨_,⟨y,p,rfl⟩,rfl⟩

private lemma through (x : (h.height i).Leaves R.p R.k R.σ) :
    EO.pull (displayMap h i) (display_selected h i)
      (EO.pull (cropMap _) (crop_selected _) x)
    = EO.pull (h.tap i Unit) (h.tap_cap i Unit) x := by
  have e : ptMap (display h i ≫ crop (h.height i)) ⁻¹'
      ((h.height i).cape R.p R.k R.σ Unit) = h.band i Unit := by
    rw [display_crop]; exact h.tap_cap i Unit
  rw [← EO.pull_trans _ _ _ _ e]
  refine eq_pull _ _ _ _ (display_crop ..) ?_ _
  exact pb.hom_ext rfl (by
    let a := (displayMap h i).trans (cropMap _)
    let b := h.tap i Unit
    exact hom_ext fun _ w =>
      (a.src w).trans (((Space.hom_ext_iff.mp (display_crop h i)) _ _).trans (b.src w).symm))

end

private lemma op_tint {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    [BMLaws (Space k)] [CycleAPI k]
    {X Z : Space k} {G : GD X} {s : Set X.Pt} {p : X ⟶ Z} [Zariski Z]
    (hs : EO.Support G s) (h : G.Steady p) (r : A Z) (x : EO G s) :
    EO.op (EO.tint hs h r x) = Op.scale (A.pull p r) (EO.op x) := by
  have e : (EO.atlas G s).profile.rest h = p := (EO.atlas G s).profile.cover_rest h
  change Op.scale (A.pull ((EO.atlas G s).profile.rest h) _) _ = _
  rw [e]
  rfl

private lemma sup_pull {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
    [BMLaws (Space k)] [CycleAPI k]
    {X Y : Space k} {s : Set X.Pt} {t : Set Y.Pt}
    (f : X ⟶ Y) (e : ptMap f ⁻¹' t = s) (hs : IsClosed s) (x : SupOp t) :
    SupOp.pull f e x = SupOp.enlarge e.subset (SupOp.pull f rfl x) := by
  subst s
  exact (SupOp.enlarge_self hs _).symm

variable [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]

variable [Orientation R.k] [BMLaws (Space R.k)] [CycleAPI R.k]
  [Zariski S.auxiliary]
  [ReelBase R] [ReelLegend R] [ReelTap R] [ReelTrim R]
  {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I)

set_option backward.isDefEq.respectTransparency.types false in
lemma charged [MarkerAPI R.p R.k R.n R.E]
    [FlatBasic R.k] [ChowModelAPI R.k] [BranchExcisionAPI R.k]
    (s : Shows (h.height i)) : Charged h i := by
  let L := h.height i
  have hs : EO.Support (galleryAct L).gd (selected L) := ⟨s.closed,palette.stable_cap _ _⟩
  intro w x y eqn
  let b (e : Ray S i) := EO.pull (cropMap L) (crop_selected L)
    (L.petal R.p R.k R.σ (x e))
  let c (e : Ray S i) := EO.tint hs (steady L) (S.trimPower i e.exp) (b e)
  have image : ∑ e, c e = y := by
    apply s.bijective.injective
    rw [map_sum, eqn, interpret, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [LinearMap.comp_apply, LinearMap.proj_apply, principal,
        LinearMap.comp_apply, LinearMap.comp_apply]
    have be := palette.Wrap.focus_bank (spine_branch L).bproper.rep
      (L.closed_cape ..) s.closed (L.colorable R.p R.k R.σ) (prod.map_fst_pb _ _)
      (L.wrap ..) w (uBranch.pd _ _ (bounded.ι ..) (x e))
    rw [← sup_pull _ (crop_selected L) s.closed] at be
    unfold c b
    rw [op_tint, EO.op_pull, SlotLevel.op_petal]
    refine (congrArg (Op.scale _) be).trans (scale_focus w s.branch.bproper.rep s.closed _ _ _ ?_)
    rw [← A.pull_comp, decoration, ← Category.assoc, w.comm]
    rfl
  rw [← image, map_sum, print]
  refine Finset.sum_congr rfl fun e _ => ?_
  have d : display h i ≫ decoration L = h.decoration i := by
    erw [decoration, ← Category.assoc, palette.bank_proj]
    rfl
  unfold c b
  rw [EO.pull_tint _ _ _ d (h.decoration_steady i), through,
      h.tap_petal, ← h.legend_power]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
