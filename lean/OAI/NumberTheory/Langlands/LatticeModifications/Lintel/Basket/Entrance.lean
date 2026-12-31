module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket.Stores
public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-! # Entrance to a comb -/

public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket

open Langlands
open Wall Langlands.AG Space Cup GD

section

variable {k : Type} [Field k] {X Y Z : Space k}

lemma here_app (x : X (baseAlg k)) :
    (here x).app (A := baseAlg k) () = x := by
  change X.map (fromBase _) x = _
  rw [fromBase_baseAlg, Space.map_id]

lemma here_bpt (x : X (baseAlg k)) : bpt (here x) = ratPt x := by
  change point ((here x).app (A := baseAlg k) ()) _ = _
  rw [here_app]
  rfl

variable [IsAlgClosed k] [ChartDimAPI k]

lemma ext_rat (hx : Charted X) (hy : PerfectQP Y) (f g : X ⟶ Y)
    (h : ∀ x : X (baseAlg k), f.app x = g.app x) : f = g := by
  let p := pb.lift f g (f := toPt _) (g := toPt _) (Subsingleton.elim ..)
  have hd := hy.qcSepScheme.separated.diagonal
  have hu := hd.pt.isClosed_range.preimage (continuous_ptMap p)
  obtain ⟨i, e⟩ := hd.exists_lift hx.reduced p (by
    rintro _ ⟨x, rfl⟩
    by_contra bad
    obtain ⟨z, hz⟩ := hx.exists_ratPt hu.isOpen_compl.isLocallyClosed ⟨x, bad⟩
    apply hz
    refine ⟨ratPt (f.app z), ?_⟩
    rw [ptMap_ratPt, ptMap_ratPt]
    exact congrArg _ (Subtype.ext (Prod.ext rfl (h z))))
  refine hom_ext fun _ x => ?_
  have t := congrArg (·.app x) e
  exact (congrArg (·.1.1) t).symm.trans (congrArg (·.1.2) t)

/-- Singleton pullback criterion at k-points. -/
lemma pullSite (hx : PerfectQP X) (hy : PerfectQP Y) (hz : Charted Z)
    (f : X ⟶ Z) (g : Y ⟶ Z) (i : pt k ⟶ X) (j : pt k ⟶ Y)
    (w : i ≫ f = j ≫ g)
    (h : ∀ (x : X (baseAlg k)) y, f.app x = g.app y → i.app () = x ∧ j.app () = y) :
    IsPullback i j f g := by
  have b := (hx.pb hy hz f g).charted
  have q := ext_rat b hx (toPt _ ≫ i) (pb.fst ..) (fun x => (h _ _ x.2).1)
  have r := ext_rat b hy (toPt _ ≫ j) (pb.snd ..) (fun x => (h _ _ x.2).2)
  refine isPullback_of_app w (fun _ _ _ _ _ => rfl) ?_
  intro A x y e
  let z : pb f g A := ⟨(x, y), e⟩
  exact ⟨(), congrArg (·.app z) q, congrArg (·.app z) r⟩

omit [IsAlgClosed k] in
lemma one_visible (hp : PerfectQP (pt k)) (hx : Charted X) (hy : PerfectQP Y)
    {f : X ⟶ Y} (hf : Etale f) (x : X (baseAlg k)) :
    ∃ U, IsOpen U ∧ ratPt x ∈ U ∧ ∀ z, ratPt z ∈ U → f.app z = f.app x → z = x := by
  have s := pb.isPullback f (here (f.app x))
  let p := pb.fst f (here (f.app x))
  have P := hx.pullback hp.charted hy.charted s
  have tp := P.t0
  have e0 (y : (pt k).Pt) : y = basePt k := by
    cases y with
    | point A _ q =>
      exact (point_map (fromBase A) (X := pt k) () q).trans
        (congrArg _ (show (primeMap (fromBase A) q : PrimeSpectrum k) = _ from
          Subsingleton.elim ..))
  have d (y : (pt k).Pt) : dimCl y = 0 :=
    dimCl_eq_zero.mpr (by
      intro z _
      exact ((e0 z).trans (e0 y).symm).le)
  have q (z) : dimCl z = 0 :=
    (P.dimCl_etale hp.charted (ChartedAPI.etale_base hf s) z).symm.trans (d _)
  have hd := P.finite_hasDim (n := 0) (dim_le_iff.mpr (fun z => by rw [q]; exact le_rfl))
  have close : ∀ A : Set (pb f (here (f.app x))).Pt, IsClosed A := by
    intro A
    have hf : A.Finite := hd.subset fun z _ => by
      change HasDim z (↑(0 : ℕ))
      exact (hasDim_natCast ..).mpr (q z)
    rw [← Set.biUnion_of_singleton A]
    exact hf.isClosed_biUnion fun z _ =>
      isMax_iff_closed.mp (dimCl_eq_zero.mp (q z))

  let A := {z | ptMap p z ≠ ratPt x}
  have hp' : ClosedImm p := (closed_site hy _).base s.flip
  refine ⟨_, (hp'.pt.isClosedMap A (close A)).isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, eq⟩; exact hz eq
  · intro z hz e
    apply hx.ratPt_injective
    by_contra h
    obtain ⟨y, r, _⟩ := s.exists_app z () (by rw [here_app, e])
    have ey : ptMap p (ratPt y) = ratPt z := (ptMap_ratPt ..).trans (congrArg _ r)
    exact hz ⟨_, fun e => h (ey.symm.trans e), ey⟩

end

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
variable [NeZero O.level]
  {x : S.atlas O.level (baseAlg R.k)} {c : Comb x} {y : O.sp (baseAlg R.k)}
  {p : Pocket O c} {B : Booth M p} {H : Shelf M}

variable [ChartDimAPI R.k]

omit [NeZero O.level] in
lemma entry (a : Yard O) (hc : OpenImm c.inc)
    {z : O.space (baseAlg R.k)} (hz : O.forget.app z = c.inc.app c.site)
    {s : Set c.X.Pt} (hs : IsOpen s) (site : ratPt c.site ∈ s) :
    ∃ (E : Space R.k) (i : E ⟶ O.space) (j : E ⟶ c.X) (e : E (baseAlg R.k)),
      PQPChart i ∧ j ≫ c.inc = i ≫ O.forget ∧ Set.range (ptMap j) ⊆ s ∧
      i.app e = z ∧ j.app e = c.site ∧ (∀ y, j.app y = c.site → y = e) := by
  obtain ⟨X, u, p, cover⟩ := a.valid.charted.atlas
  obtain ⟨w, ew⟩ := p.charted.exists_ratPt_lift a.valid.charted (cover (ratPt z))
  obtain ⟨U, op, mem, alone⟩ := one_visible (PerfectQP.pt R.p) p.charted (a.line.prod a.atlas)
    (a.valid.etale p) w
  have ov := op.inter ((hc.isOpenMap _ hs).preimage (continuous_ptMap (u ≫ O.forget)))
  generalize hV : U ∩ _ = V at ov
  have hmem : ratPt w ∈ V := by
    rw [← hV]
    refine ⟨mem, _, site, ?_⟩
    rw [ptMap_ratPt, ptMap_ratPt, Space.comp_app, ew, hz]
  let q := (X.onSet V).ι
  have oq := openImm_onSet ov
  have eqp := p.domain.openImm oq
  have m (v) : ptMap q v ∈ U ∧ ptMap (u ≫ O.forget) (ptMap q v) ∈ ptMap c.inc '' s :=
    hV.ge ((range_ptMap_onSet _).le ⟨_, rfl⟩)
  obtain ⟨e, ee⟩ := eqp.charted.exists_ratPt_lift p.charted (f := q)
    ((range_ptMap_onSet _).ge hmem)
  obtain ⟨j, r⟩ := hc.exists_lift ((q ≫ u) ≫ O.forget) (by
    rintro _ ⟨v, rfl⟩
    obtain ⟨b, _, e⟩ := (m v).2
    exact ⟨b, by rw [Category.assoc, ptMap_comp]; exact e⟩)
  let := oq.mono
  let := hc.mono
  rw [Category.assoc] at r
  refine ⟨_, q ≫ u, j, e, ⟨eqp, ChartedAPI.etale_comp oq.etale p.etale⟩, r, ?_,
    (congrArg _ ee).trans ew, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨b, hb, r'⟩ := (m v).2
    rw [← ptMap_comp, ← r, ptMap_comp] at r'
    exact hc.injective r' ▸ hb
  · apply app_injective c.inc
    rw [← Space.comp_app, r, Space.comp_app, ee, Space.comp_app, ew, hz]
  · intro y ry
    apply app_injective q
    rw [ee]
    apply alone _ (by rw [← ptMap_ratPt]; exact (m _).1)
    rw [← Space.comp_app, ← r, Space.comp_app, Space.comp_app, ry, ew, hz]

lemma from_pt {k : Type} [Field k] {X : Space k} {i j : pt k ⟶ X}
    (h : i.app (A := baseAlg k) () = j.app ()) : i = j :=
  hom_ext fun A _ => (i.naturality (fromBase A) ()).trans
    ((congrArg _ h).trans (j.naturality ..).symm)

set_option backward.isDefEq.respectTransparency.types false in
omit [ChartDimAPI R.k] in
lemma baseWing {P} (hc : c.Sound P) :
    (earth _ _).app () = c.W.app c.site := by
  rw [Comb.W, Space.comp_app, hc.at_full, earth, here_app]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma intoPocket (a : Yard O) {P} (hc : c.Sound P) (op : OpenImm c.cut)
    (hy : O.spBase.app y = x) {s : Set c.X.Pt} (hs : IsOpen s) (site : ratPt c.site ∈ s) :
    ∃ p : Pocket O c, p.Fit (O.spIncl.app y) ∧ Set.range (ptMap p.localize) ⊆ s ∧
      (∀ v, p.localize.app v = c.site → v = p.cut.app p.site) := by
  obtain ⟨E, i, j, e, qi, sq, into, ie, je, once⟩ :=
    entry a hc.raw (z := O.spIncl.app y) (Prod.ext
      (y.2.trans hc.at_time.symm) (hy.trans hc.at_base.symm)) hs site
  have et : Etale j :=
    ChartedAPI.etale_of_comp (sq.symm ▸ a.valid.etale qi) hc.raw.etale
  have wing := pb.isPullback (j ≫ c.W) (earth _ _)
  have we : (j ≫ c.W).app e = (earth _ _).app () := by rw [Space.comp_app, je, baseWing hc]
  let p : Pocket O c := ⟨E, i, j, _, pb.fst (j ≫ c.W) (earth _ _), ⟨(e, ()), we⟩⟩
  have pt := PerfectQP.pt (k:=R.k) R.p
  have qp := qi.domain.pullback pt (a.meadow _).charted wing
  let zero := prod.lift R.origin (earth _ S.Rung)
  have aim : c.aim.app c.site = zero.app () := by
    refine Prod.ext hc.at_time ?_
    change c.z.app _ = (earth _ _).app ()
    rw [Comb.z, Space.comp_app, hc.at_full, earth, here_app]
    rfl
  refine ⟨p, ⟨qi, sq, ⟨qp, ?_⟩, wing.flip, je, ie, ?_⟩, into, once⟩
  · apply ChartedAPI.etale_base (v := prod.lift (𝟙 _) (toPt _ ≫ earth _ _)) (u := p.cut)
      (ChartedAPI.etale_comp et op.etale)
    refine isPullback_of_app (hom_ext fun _ v => Prod.ext rfl v.2)
      (fun _ _ _ e _ => Subtype.ext (Prod.ext e rfl)) ?_
    intro _ x y eq
    exact ⟨⟨(x, ()), congrArg Prod.snd eq⟩, rfl, congrArg Prod.fst eq⟩
  · refine pullSite pt qp (a.line.prod (a.meadow _)).charted _ _ _ _ (from_pt ?_) ?_
    · rw [Space.comp_app (here _), here_app]
      change zero.app () = c.aim.app (j.app e)
      rw [je, aim]
    intro _ v eq
    rw [here_app]
    refine ⟨rfl, Subtype.ext (Prod.ext (once _ ?_).symm rfl)⟩
    let := op.mono
    exact app_injective c.cut (Prod.ext (eq.symm.trans aim.symm) (v.2.trans (baseWing hc)))

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Basket
