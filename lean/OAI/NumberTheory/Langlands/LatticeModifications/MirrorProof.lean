module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedMirror
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelCanonical
public import OAI.NumberTheory.Langlands.AG.ChowEuler

import OAI.NumberTheory.Langlands.LatticeModifications.LoftLaw
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost
import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.LatticeModifications.FullRational
import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen

/-! The checks in `MarkedMirror`. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Mirror
open AG Space


private lemma follows {k : Type} [Field k] [IsAlgClosed k]
    [ChowBM k] [Biv (Space k)] [OpDetectAPI k]
    {X Y : Space k} {f : X ⟶ Y} {u v : Op f} {d : ℤ}
    (hu : u.HasDegree d) (h : v.Strong d)
    (eq : ∀ y : pt k ⟶ Y, u.base (pb.isPullback y f).flip = v.base (pb.isPullback y f).flip) :
    u = v := by
  apply sub_eq_zero.mp
  obtain ⟨q,hq⟩ := h.exists_divide (.id _) (Category.id_comp f) (u-v)
  have hq0 : q.HasDegree 0 := by
    simpa using hq.2 d ((Op.graded f d).sub_mem hu h.degree)
  suffices q = 0 by rw [← hq.1,this]; exact map_zero (Op.thenAsₗ _ _)
  refine OpDetectAPI.zero hq0 (fun x => ?_)
  let y := x ≫ f
  let s := (pb.isPullback y f).flip
  let i := s.lift x (𝟙 _) (Category.id_comp y).symm
  rw [← show i ≫ pb.snd .. = x from s.lift_fst .., A.pull_comp]
  suffices A.pull (pb.snd y f) q = 0 by rw [this,map_zero]
  apply (h.base s).injective (.id _) (Category.id_comp _)
  dsimp only
  refine Eq.trans ?_ (map_zero (Op.thenAsₗ _ _)).symm
  rw [A.pull_apply, ← Op.thenAs_base _ _ h.rep (.id _) s (.id_vert _)
    (Category.id_comp _) (e := Category.id_comp f), hq.1]
  refine (map_sub (Op.baseₗ s) _ _).trans (sub_eq_zero.mpr (eq y))


variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]


variable {p k n E} in
private lemma liftable (l : ℕ∞) (hl : 0 < l) {A : CommAlgCat.{0} k}
    [PerfectRing A p] (j : isoJet p k n E l A) :
    ∃ b, j = isoJet.ofGauge l ((isoJet.src ..).app j) b := by
  obtain ⟨L,x,rfl⟩ := isoJet.exists_pt hl j
  refine ⟨ghostGauge.pt x,?_⟩
  rw [isoJet.src_pt,isoJet.ofGauge_pt]


set_option backward.isDefEq.respectTransparency.types false in
lemma glass (A : CommAlgCat.{0} k) [PerfectRing A p] : Glass p k n E A where
  lattice := Lats.pt_bijective
  maps := Lats.pt_map
  standard := Lats.pt_std
  bounded := Lats.within_pt
  translated := latSpace.ghost_pt
  frobenius σ := latSpace.F_pt _ σ
  gallery _ := Chain.pt_bijective
  gauge := ghostGauge.pt_bijective
  natural := ghostGauge.pt_map
  shift _ := fx_pt
  src _ := isoJet.src_pt
  tgt _ := isoJet.tgt_pt
  jet _ := isoJet.ofGauge_pt
  jet_eq _ _ _ _ _ := isoJet.pt_eq_iff
  lower := isoJet.lower_pt
  jet_map _ := isoJet.map_pt
  full _ _ _ h := funext fun i => (h i).top
  laurent := Ghost.laurent_inj
  finite := Lats.commens_gauge_std_iff
  vertex := lat.pt_lattice
  residue _ := lat.isBC_residue _
  residue_map := lat.map_residue
  kernel _ := chain.panel_test
  digits _ := PerfectEquiv.proj _ _ _
  edit P t z L x y a b := by
    have h : (P.chart.app (t,z)).val.2 =
        ((P.chart ≫ isoBundle.jet ..).app (t,z)) := rfl
    rw [h, isoBundle.Pen.chart, isoBundle.lift_jet]
    simp only [isoJet.comp_app, Space.comp_app, Space.prod.fst_app, Space.prod.snd_app,
      a, b, teich.bead_app, isoJet.follow_pt_eq]

lemma represents : Represents p k n E where
  exact_match r d hd := by
    constructor
    · intro h
      obtain ⟨b,c⟩ := liftable _ (r.pos.trans_le r.le) d.1.clutch
      obtain ⟨x,j⟩ := liftable _ r.pos d.2.2
      refine exhibited_iff.mpr ⟨x⁻¹,b,witness r h hd ⟨c,?_⟩⟩
      rw [inv_inv]
      rwa [(key_fits r h hd).std] at j
    · intro h
      obtain ⟨_,_,w⟩ := exhibited_iff.mp h
      exact w.mem_perfect
  any_lift r _ d branch hd _ _ c j :=
    witness r branch hd ⟨by rw [d.1.start]; exact c,j⟩
  lift_key r _ _ b h := (key_fits r b h).std

variable {p k n E} in
private lemma framed_half (l : ℕ) (x y : pt k ⟶ latSpace p k n E) :
    ∃ a : pt k ⟶ isoJet p k n E l, a ≫ isoJet.src .. = x ∧ a ≫ isoJet.tgt .. = y := by
  obtain ⟨a,h⟩ := (isoJet.ends_zarSurj (l := l) ((prod.lift x y).app (A := baseAlg k) ())).localRing
  rw [Space.map_id] at h
  refine ⟨(ptIso k).hom ≫ ofPoint a,
    Space.hom_ext fun A _ => ?_,Space.hom_ext fun A _ => ?_⟩
  · change (isoJet.src ..).app ((isoJet ..).map (fromBase A) a) = _
    erw [Hom.naturality, show (isoJet.src ..).app a = x.app () from congrArg Prod.fst h,
      ← Hom.naturality]
    rfl
  · change (isoJet.tgt ..).app ((isoJet ..).map (fromBase A) a) = _
    erw [Hom.naturality, show (isoJet.tgt ..).app a = y.app () from congrArg Prod.snd h,
      ← Hom.naturality]
    rfl

variable [ChowBM k] [Biv (Space k)] [Orientation k]
    [JetOrientation p k n E] [JetOrientationLaws p k n E]

lemma measure [JetDigitIso p k n E] [JetDigitLaw p k n E] [IsAlgClosed k]
    [OpDetectAPI k] : Measure p k n E where
  liftable := liftable
  framed l i o := by
    obtain ⟨a,a₀,a₁⟩ := framed_half l i (toPt _ ≫ latSpace.stdHom ..)
    obtain ⟨b,b₀,b₁⟩ := framed_half l (toPt _ ≫ latSpace.stdHom ..) o
    exact ⟨a,b,a₀,a₁,b₀,b₁⟩
  pen := inferInstance
  digit := inferInstance
  composed := inferInstance
  unique_end l α ha lit := by
    apply follows ha (JetOrientationLaws.strong _)
    intro y
    exact lit (y ≫ prod.fst) (y ≫ prod.snd)


variable [ChainOrientation p k n E] [MarkerOrientation p k n E]
    [ChainOrientationLaws p k n E] [MarkerOrientationLaws p k n E]
    [LoftLaw p k n E] [JetHomotopy p k n E]

omit [Orientation k] in
variable {p k n E} in
lemma calibration {σ : E ≃ E} {w : List (Step n E)}
    {a t l : ℕ} (r : MarkRange w a t l)
    {Y : Space k} {f : Y ⟶ marked p k σ w}
    (hf : marked.MapsBounded f a) : Calibration r hf where
  map_hut := pane_base ..
  pane_add y _ _ c j := (balance r hf (stage_le r) (level_le r) y).gauge c j
  footprint z x i := by
    simp only [sill,i,isoJet.reverse_ofGauge,isoJet.shift_ofGauge]
  cartesian := loft_pb ..
  digits β := by
    have h := joist_homotopy (f := f) (l := l) (level_le r) (Nat.cast_pos.mp r.pos)
    have y := (MarkerOrientationLaws.calibrated r hf).rep
    change _ ↔ β.thenAs (joist f l (level_le r)) rfl = roof r hf (stage_le r) (level_le r)
    rw [LoftLaw.formula r hf, ← floor_rule _ _ _ _ y,
      (h.bijective.right_injective y h.rep rfl).eq_iff]
  cap hy x α := by
    have b := MarkerOrientationLaws.calibrated r hf
    have u := returnLeg.strong_orient w l (latSpace.F p k n 1 σ) (𝟙 _)
    erw [← Op.poincare_rule (p := project t l f) (q := pb.snd ..) u b hy x,
      (u.injective (Op.poincare_rep (p := project t l f) (q := pb.snd ..) u b hy) rfl).eq_iff]
    rfl
  project_ok hy :=
    Op.poincare_rep (p := project t l f) (q := pb.snd ..)
      (returnLeg.strong_orient w l (latSpace.F p k n 1 σ) (𝟙 _))
      (MarkerOrientationLaws.calibrated r hf) hy
  all := pd_gradedIso r hf

lemma fits [GrassChowAPI k] [FlatBasic k] [TotalChowAPI k]
    [IsAlgClosed k] [OpDetectAPI k] [ChowModelAPI k] [Grass.API]
    [PanelNormalization p k n E] [JetDigitIso p k n E] [JetDigitLaw p k n E]
    [MarkProper p k n E] [MarkerAPI p k n E] : Fits p k n E where
  clear := by constructor <;> intros <;> exact ⟨inferInstance,inferInstance⟩
  concrete := glass p k n E
  zero := inferInstance
  gallery := chain.orient_strong p k
  theta _ _ _ := returnLeg.strong_orient ..
  digit_fiber l := by
    have h : BSmooth (AffSpace.π (pt k) (Teich.Index n E l))
        (Nat.card (Teich.Index n E l)) := AffSpace.bsmooth ..
    rw [← zero_add (Nat.card _)]
    exact ((Teich.openImm k n E l).bsmooth.comp h).flat
  digit_proj l := ChowModelAPI.proj_equiv ..
  fiber s := by
    rw [← s.dim_gr]
    exact (grass_smooth (latSpace.hasRank_red ..) _).flat
  normalized := inferInstance
  panel_iso s := chain.panel_iso p k s
  panel := chain.panel_bequiv p k
  chain := inferInstance
  jets := measure ..
  drop := inferInstance
  represents := represents ..
  proper := inferInstance
  branch := inferInstance
  orientation := inferInstance
  test r _ _ hf := calibration r hf

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Mirror
