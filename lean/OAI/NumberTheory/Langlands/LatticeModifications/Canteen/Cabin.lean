module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Charged
public import OAI.NumberTheory.Langlands.AG.Section
import OAI.NumberTheory.Langlands.AG.QC.DualIso
import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Both
public import OAI.NumberTheory.Langlands.AG.Well

import OAI.NumberTheory.Langlands.AG.Parts

/-!
# Graded top cycle over a big open
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Lintel

variable {k : Type} [Field k]
  [ChowBM k] [Biv (Space k)] [ChartChow k]
  {X Y Z B B' : Space k}

structure Cabin (U : Set B.Pt) (d : ℤ) (c : CH B) (f : X ⟶ B) (z : CH X) : Prop where
  base : Lintel.Draft B d U
  draft : Lintel.Draft X d (ptMap f ⁻¹' U)
  proper : PQPProper f
  iso : IsoAbove f U
  grade : z ∈ AG.grade X d
  send : push f z = c

section
variable [ChartDimAPI k] [ECyAPI k]
  {U : Set B.Pt} {d : ℤ} {c : CH B} {f : X ⟶ B} {z : CH X}

namespace Cabin

lemma extend (h : Cabin U d c f z)
    {t : B' ⟶ B} {a : Y ⟶ X} {f' : Y ⟶ B'} (r : IsPullback a f' f t)
    (ht : PQPChart t) :
    Cabin (ptMap t ⁻¹' U) d (etPull t c) f' (etPull a z) := by
  have p := h.proper.base r
  have y := p.rep.domain ht.domain
  have ea := ht.etale.base r.flip
  refine ⟨h.base.etale ht.domain ht.etale, ?_, p, h.iso.base r,
    etPull_grade h.draft.pqp y ea h.grade, ?_⟩
  · rw [← Set.preimage_comp, ← ptMap_comp', ← r.w, ptMap_comp', Set.preimage_comp]
    exact h.draft.etale y ea
  · rw [← h.send,
      etPull_push h.base.pqp ht.domain h.draft.pqp ht.etale r.flip
        (h.proper.bproper_of_target h.base.pqp)]

lemma ext (h : Cabin U d c f z) {z'} (g : z' ∈ AG.grade X d) (e : push f z' = c) :
    z' = z := by
  obtain ⟨V, i, b⟩ := Both.mk_open h.iso h.base.op
  have v := h.draft.pqp.openImm b.left
  refine Both.top_ext v h.draft.pqp b.left.etale h.draft.dim
    (fun x hx => b.range_left.ge (h.draft.hit x hx)) g h.grade ?_
  have := v.good
  have ee (w) : etPull (i ≫ f) (push f w) = etPull i w := by
    rw [etPull_push h.base.pqp v h.draft.pqp b.right.etale b.sq.flip
        (h.proper.bproper_of_target h.base.pqp),
      BMLaws.push_id]
  rw [← ee, ← ee, e, h.send]

lemma tandem [CycleAPI k] (h : Cabin U d c f z)
    {f' : Y ⟶ B} {z'} (h' : Cabin U d c f' z')
    (w : PerfectQP Z) {a : Z ⟶ X} {b : Z ⟶ Y}
    (ha : PQPProper a) (hb : PQPProper b) (r : a ≫ f = b ≫ f')
    (iso : IsoAbove a (ptMap f ⁻¹' U)) (hd : Dense (ptMap a ⁻¹' (ptMap f ⁻¹' U))) :
    ∃ t, push a t = z ∧ push b t = z' := by
  obtain ⟨t, u⟩ := Well.lift_top h.draft.pqp h.draft.dim h.draft.op h.draft.hit w ha iso hd h.grade
  have := h.draft.pqp.good
  have := h'.draft.pqp.good
  have := h.base.pqp.good
  have := w.good
  have pa := ha.bproper_of_target h.draft.pqp
  have pb := hb.bproper_of_target h'.draft.pqp
  have deg : DegMap (AG.grade Z) (AG.grade X) 0 (push a) := fun _ _ g =>
    by rw [sub_zero]; exact BMLaws.push_grade pa g
  have ea := deg.map_proj (CycleAPI.split Z) (CycleAPI.split X) d t
  rw [sub_zero, u, (CycleAPI.split X).proj_self h.grade] at ea
  refine ⟨_, ea, h'.ext (BMLaws.push_grade pb ((CycleAPI.split Z).proj_mem d t)) ?_⟩
  rw [← h.send, ← ea, ← BMLaws.push_comp pb (h'.proper.bproper_of_target h.base.pqp),
    ← r, BMLaws.push_comp pa (h.proper.bproper_of_target h.base.pqp)]

end Cabin
end

section
open QC
omit [ChowBM k] [Biv (Space k)] [ChartChow k]
abbrev Mark.stamp (D : Mark X) := D.L.secStamp D.s
abbrev Mark.ideal (D : Mark X) := D.stamp.ideal

lemma Mark.good (D : Mark X) : D.ideal.good = D.s.nonvanishing := D.L.good_secIdeal D.s

lemma Mark.link {D D' : Mark X} (r : D.stamp.Regular) (h : D'.ideal = D.ideal) :
    ∃ e : D.L.sheaf ≅ D'.L.sheaf, D'.s = D.s.map e.hom := by
  let e : D.L.dual.sheaf ≅ D'.L.dual.sheaf := (r.iso h).symm
  let e' := dualIso D.L.bund.dual D'.L.bund.dual e
  have he : (D.s.map (bidualIso D.L.bund).hom).map e'.hom =
      D'.s.map (bidualIso D'.L.bund).hom :=
    Sec.ext fun A x => LinearMap.ext fun v =>
      congrArg (·.app x v) (r.iso_hom h)
  refine ⟨bidualIso D.L.bund ≪≫ e' ≪≫ (bidualIso D'.L.bund).symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Sec.map_comp, Sec.map_comp, he,
    ← Sec.map_comp, Iso.hom_inv_id, Sec.map_id]
end

structure Tie (U : Set X.Pt) (D D' L L' : Mark X) : Prop where
  big : U ⊆ D.s.nonvanishing
  ample : U ⊆ L.s.nonvanishing
  agree : Well.Agree U D'.ideal D.ideal
  through : Well.Through U D.zeros L'.ideal L.ideal

omit [ChowBM k] [Biv (Space k)] [ChartChow k] in
lemma Tie.modify [Well.Inputs k] [ChartedAPI k] {U} (hu : IsOpen U) (hx : PerfectQP X)
    {D D' L L'} (h : Tie U D D' L L') :
    ∃ (Z : Space k) (f : Z ⟶ X), PerfectQP Z ∧ PQPProper f ∧ IsoAbove f U ∧
      Dense (ptMap f ⁻¹' U) ∧
      (D.pull f).stamp.Regular ∧ (D'.pull f).ideal = (D.pull f).ideal ∧
      ∀ {F} (i : F ⟶ Z), Set.range (ptMap (i ≫ f)) ⊆ D.zeros →
        send (i ≫ f) (issue L.L) = send (i ≫ f) (issue L'.L) := by
  obtain ⟨Y, g, hy, hg, ig, -, fee⟩ := Well.joint_through hx hu
    (D.s.isClosed_zeroSet D.L.isLine.isBundle) L.stamp L'.stamp
    (show U ⊆ L.ideal.good from L.good.symm ▸ h.ample) h.through
  have gbig : ptMap g ⁻¹' U ⊆ (D.pull g).stamp.ideal.good := by
    change _ ⊆ (D.ideal.pull g).good
    rw [QIdeal.good_pull, D.good]
    exact Set.preimage_mono h.big

  obtain ⟨Z, t, hz, ht, it, den, reg, e⟩ := Well.joint hy (hu.preimage (continuous_ptMap g))
    (D.pull g).stamp gbig (D'.pull g).stamp.e (D'.pull g).stamp.fg (h.agree.pull g)
  refine ⟨_, _, hz, ht.comp hg, it.comp ig, ?_, reg, e, ?_⟩
  · rw [ptMap_comp', Set.preimage_comp]; exact den
  intro F i hi
  rw [← Category.assoc] at hi ⊢
  obtain ⟨s⟩ := fee (i ≫ t) hi
  let a := L.L.pull ((i ≫ t) ≫ g)
  let b := L'.L.pull ((i ≫ t) ≫ g)
  have eq : a.dual.cls = b.dual.cls := QC.Line.cls_eq s.symm
  rw [QC.Line.cls_dual, QC.Line.cls_dual, neg_inj] at eq
  rw [send_issue, send_issue]
  exact congrArg RealCoeff.of eq

variable [Orientation k] [Good (pt k)] [ChartDimAPI k] [ECyAPI k]
  [CycleAPI k] [FlatAPI k] [TotalChowAPI k] [CarrierAPI k] [ChernAPI k] [EulerOnAPI k]

/-- Comparison on two models over a common base. -/
theorem tandem_charge [Well.Inputs k]
    {U d c} {f : X ⟶ B} {z} {g : Y ⟶ B} {z'}
    (h : Cabin U d c f z) (h' : Cabin U d c g z')
    {n} {D L : Mark X} {D' L' : Mark Y} {r : ℝ} {q q'}
    (hx : Charge n D (r • issue L.L) z q) (hy : Charge n D' (r • issue L'.L) z' q')
    (tie : Tie (ptMap (pb.fst f g ≫ f) ⁻¹' U)
      (D.pull (pb.fst f g)) (D'.pull (pb.snd f g))
      (L.pull (pb.fst f g)) (L'.pull (pb.snd f g))) :
    q' = q := by
  have s := pb.isPullback f g
  obtain ⟨Z, t, hz, ht, it, den, reg, e, fee⟩ := tie.modify
    (h.base.op.preimage (continuous_ptMap _))
    (h.draft.pqp.pullback h'.draft.pqp h.base.pqp.charted s)
  have pa := ht.comp (h'.proper.base s.flip)
  have pb := ht.comp (h.proper.base s)
  rw [ptMap_comp', Set.preimage_comp] at it den
  obtain ⟨y, ey, ey'⟩ := h.tandem h' hz pa pb
    (by rw [Category.assoc, Category.assoc, s.w])
    (it.comp (h'.iso.base s.flip))
    (by rw [ptMap_comp', Set.preimage_comp]; exact den)

  have cx := hx.lift h.draft.pqp hz (.inl ⟨pa.bproper_of_target h.draft.pqp, ey⟩)
  have cy := hy.lift h'.draft.pqp hz (.inl ⟨pb.bproper_of_target h'.draft.pqp, ey'⟩)
  obtain ⟨l, eq⟩ := Mark.link reg e
  refine cy.unique (cx.replace l eq ?_) hz
  intro F i hi
  rw [send_comp, send_comp, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    send_issue (Space.pb.fst ..), send_issue (Space.pb.snd ..), ← send_comp, ← send_comp]
  congr 1
  apply fee i
  rintro _ ⟨p, rfl⟩
  rw [ptMap_comp, ← Set.mem_preimage, ← Mark.pull_zeros]
  exact hi.range.le ⟨_, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
