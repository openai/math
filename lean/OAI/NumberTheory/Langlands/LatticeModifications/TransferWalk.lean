module

public import OAI.NumberTheory.Langlands.LatticeModifications.TransferPD
public import OAI.NumberTheory.Langlands.LatticeModifications.FineryPD
public import OAI.NumberTheory.Langlands.AG.ChowModel
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.LatticeModifications.StampGeo
import OAI.NumberTheory.Langlands.AG.StrongIso

/-! Factor relative low leg through two cartesian comparison steps. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {k : Type} [Field k]
    [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k] [AffineEtaleAPI k]

omit [AffineEtaleAPI k] in
private lemma walk {A B C D D' E H : Space k}
    {p : D ⟶ A} {p' : D' ⟶ B} {q : E ⟶ B} {r : H ⟶ C}
    {a : B ⟶ A} {b : C ⟶ B} {c : C ⟶ A}
    {i : D' ⟶ D} {j : E ⟶ D'} {k' : H ⟶ E} {f : H ⟶ pb p c}
    (rp : BRep p)
    (s : IsPullback i p' p a)
    (e : j ≫ p' = q) (he : Etale j) (hj : BFlat j 0)
    (t : IsPullback k' r q b)
    (bc : b ≫ a = c)
    (hi : k' ≫ j ≫ i = f ≫ pb.fst ..) (hr : f ≫ pb.snd .. = r)
    (α : Op p) :
    Etale f ∧ (α.base (pb.isPullback ..)).thenAs (flatOp f) hr =
        ((α.base s).thenAs (flatOp j) e).base t := by
  let u := pb.isPullback p c
  let g := s.lift (pb.fst p c) (pb.snd p c ≫ b) (by rw [u.w,Category.assoc,bc])
  have gi : g ≫ i = pb.fst .. := s.lift_fst ..
  have gp : g ≫ p' = pb.snd p c ≫ b := s.lift_snd ..
  have cart : IsPullback g (pb.snd ..) p' b :=
    IsPullback.of_right (by rw [gi,bc]; exact u) gp s
  have top : IsPullback k' f j g :=
    IsPullback.of_bot (by rw [hr,e]; exact t) (s.hom_ext
      (by rw [Category.assoc,hi,Category.assoc,gi])
      (by rw [Category.assoc,e,t.w,Category.assoc,gp,← Category.assoc,hr])) cart
  refine ⟨he.base top, ?_⟩
  rw [Op.thenAs_base _ _ (rp.base s) hj.rep cart top hr, Op.base_base, flatOp_base hj,
      α.base_congr gi bc (t := u)]

variable [ChowModelAPI k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {u v w : List (Step n E)}
    {L : SlotLevel v} {H : SlotLevel w}
    {b : uAtlas p k σ w H.l ⟶ uAtlas p k σ v L.l}
    {F : GD.Map (uAtlas.action p k σ H.room).gd (uAtlas.action p k σ L.room).gd b}
    [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]
    [ChainOrientationLaws p k n E] [JetOrientationLaws p k n E] [MarkerOrientationLaws p k n E]
    [MarkerAPI p k n E] [RiseLaw p k n E] [MarkProper p k n E]

private lemma walk_transfer (r : Transfer L H F) (c : ℚ)
    (cb : ClosedImm r.back)
    {a m : ℕ} (em : (L.l : ℕ∞) ≤ m)
    {f : bounded p k σ v L.a ⟶ marked p k σ v} (s : MarkRange v a H.t m)
    (hf : marked.MapsBounded f a)
    {j : over H.t m f ⟶ piece p k σ v L.a L.t m} (hj : Polish j)
    {u : r.source ⟶ over H.t m f} {d : uAtlas p k σ w H.l ⟶ uAtlas p k σ v m}
    (t : IsPullback u (project ..) (project ..) d)
    (ht : ∀ x, (pd H.t m f x).base t = c • pd H.t H.l _ x)
    (hd : d ≫ returnLeg.lower _ _ _ em = b)
    (hu : u ≫ j ≫ lowerOver (bounded.ι ..) le_rfl em = r.lo) :
    r.Comparison c := by
  have cp : ClosedImm r.put := .of_comp (by rw [r.put_ι]; exact bounded.closed.comp cb)
    bounded.closed.affine.separated
  have bd := bounded.ι_mapsBounded (p := p) (k := k) (σ := σ) (w := v) (a := L.a)
  have G := walk (project_rep L.range bd bounded.proper.rep)
    (MarkerAPI.atlas_cart bd L.range em).flip hj.project hj.etale
    (hj.finite.affine.bsmooth_etale hj.etale).flat t hd
    (f := r.span.rel) hu r.span.rel_proj
  refine ⟨⟨cp.base (pb_map _ _ _ rfl).flip,(G 0).1⟩, fun x => ?_⟩
  unfold GD.Action.Span.op bounded.pd
  erw [(G _).2, rise_pd L.range bd bounded.proper.rep em,
      polish_pd (L.range.increase em) bd s hf bounded.proper.rep hj,
      ht, pd_post H.range bounded.ι_mapsBounded bounded.proper.rep cp.bproper rfl]
  exact map_smul (Op.postₗ r.span.hi r.span.hi_proj) c _

variable [Refinery p k n E]

private lemma walk_lower (L H : SlotLevel w) ea et el es :
    (lowerTransfer p k σ L H ea et el es).Comparison 1 := by
  refine walk_transfer _ _ (ClosedImm.of_isIso (𝟙 _)) el
    (H.range.smaller ea) bounded.ι_mapsBounded
    (Refinery.lower bounded.ι_mapsBounded (H.range.smaller ea) (L.range.increase el) et)
    (.id_horiz _) (fun x => ?_) (Category.id_comp _) ?_
  · exact (Op.base_id _).trans (one_smul ..).symm
  · rw [lowerOver_lowerOver]; exact Category.id_comp _

private lemma walk_stamp {j : J p k n σ} (L H : SlotLevel w)
    (ea : j.Allows L.a H.a) et el es :
    (stampTransfer L H ea et el es).Comparison 1 := by
  have ci := ClosedImm.of_isIso (marked.translate j w)
  refine walk_transfer _ _ ci el H.range (bounded.ι_mapsBounded.translate ea)
    (Refinery.stamp H.range (bounded.ι_mapsBounded.translate ea) (bounded.closed.comp ci)
      (L.range.increase el) bounded.ι_mapsBounded bounded.closed et rfl)
    (.id_horiz _) (fun x => ?_) (Category.id_comp _) (Category.id_comp _)
  exact (Op.base_id _).trans (one_smul ..).symm


omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k] [AffineEtaleAPI k] [ChowModelAPI k]
    [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]
    [ChainOrientationLaws p k n E] [JetOrientationLaws p k n E] [MarkerOrientationLaws p k n E]
    [MarkerAPI p k n E] [RiseLaw p k n E] [MarkProper p k n E] [Refinery p k n E] in
private lemma roll {l m z : ℕ∞} (r : uAtlas.Room v l z)
    (r' : uAtlas.Room v m z) (h : l ≤ m) :
    uAtlas.rotate p k σ u v r' ≫ returnLeg.lower _ _ _ h = uAtlas.rotate p k σ u v r := by
  refine Space.hom_ext fun A x => returnLeg.ext rfl rfl ?_
  refine ZariskiSep.eq_of_locEq ((isoJet.locally_gauge x.clutch).mono ?_)
  rintro B φ ⟨L,g,e⟩
  rw [← returnLeg.map_clutch] at e
  rw [← returnLeg.map_clutch,← returnLeg.map_clutch,
      ← Hom.naturality, ← Hom.naturality, Space.comp_app]
  change (isoJet.lower h).app ((uAtlas.rotate _ _ _ _ _ r').app _).clutch = _
  erw [uAtlas.rotate_clutch_ofGauge _ _ e.symm, uAtlas.rotate_clutch_ofGauge r _ e.symm,
      isoJet.lower_ofGauge]
  rfl

variable (p k n E) [Swivel p k n E]

theorem transferLaw : TransferLaw p k n E where
  lower _ := walk_lower
  stamp := walk_stamp
  turn σ {u v} L H ea et el es := by
    let m := max L.l (H.t + L.a + L.a)
    have em : (L.l : ℕ∞) ≤ m := by exact_mod_cast le_max_left _ _
    have s : MarkRange (v.map (Step.map σ) ++ u) L.a H.t m :=
      ⟨L.range.path.trans et, by exact_mod_cast le_max_right ..⟩
    have room : uAtlas.Room v m H.l := by
      unfold uAtlas.Room at *
      have := H.range.clutch
      norm_cast at *
      omega
    have cb : ClosedImm (marked.unrotate p k σ u v) := by
      unfold marked.unrotate
      exact ClosedImm.of_isIso _
    have hf := bounded.ι_mapsBounded.comp (bounded.unrotate p k σ u v ea)
    have e : (bounded.unrotate p k σ u v ea ≫ bounded.ι ..) ≫ marked.rotate .. = bounded.ι .. := by simp
    refine walk_transfer _ _ cb em s bounded.ι_mapsBounded
      (Refinery.lower bounded.ι_mapsBounded s (L.range.increase em) et)
      (turnOver_cart room H.range hf e s bounded.ι_mapsBounded)
      (Swivel.turn H.range hf s bounded.ι_mapsBounded e room bounded.proper.rep)
      (roll el room em) ?_
    rw [lowerOver_lowerOver]
    refine Space.hom_ext fun A x => over_ext ?_ rfl rfl
    erw [← Space.comp_app, ← Space.comp_app, Category.assoc, lowerOver_project,
        ← Category.assoc, turnOver_project, Category.assoc, roll el room em]
    exact ((turnTransfer p k σ L H ea et el es).lo_equivariant.over x).symm

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
