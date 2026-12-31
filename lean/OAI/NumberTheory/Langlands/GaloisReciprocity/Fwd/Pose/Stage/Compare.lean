module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Span
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Knot

/-! Comparing readings with their positive translates on the passive screen. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

variable {B C D : Box d.L} {n : ℕ} {F G : Set d.M}

abbrev loft (t : Row) := d.g.W.shift (high t)

theorem reads_close (h : d.g.Close B C) (w : d.w ≤ n) :
    ∀ᶠ t in d.samples B, (d.site B t).Reads n 1 C (d.loft t) :=
  have hn := d.wider w
  (d.samples_reads ((d.fit h.near).trans_le hn)).mono fun _ g =>
    ⟨h.lens d.probe g.toLens, g.mem,
      (d.fit h.near.symm).trans_le hn, (d.Wfit _).trans_le hn⟩

theorem glow_close (h : d.g.Close B C) (hf : MeasurableSet F) :
    ∀ᶠ t in d.samples B,
      (d.site B t).sp d.stock (d.seat C) ⊓
        (d.site B t).sp d.stock (d.mark (d.loft t) F) = d.glowPanel B C F t := by
  filter_upwards [d.reads_close (B := B) h le_rfl,d.reads_near (B := B) h.near,
    d.glowPanel_lens (B := B) h.near hf] with t l g a
  have e := PMeter.eq_of_le ((d.valid _).lensPair_mono l g le_rfl (shift_mono _ d.g.wd.le))
    (by rw [(d.valid _).lensPair_carrier l, (d.valid _).lensPair_carrier g])
  rw [a,lens, ← e,show Prod.snd ⁻¹' F = (univ : Set d.M) ×ˢ F by ext; simp,
    (d.valid _).lensPair_rect l MeasurableSet.univ hf,
    PMeter.cell_univ,(d.valid _).carrier (d.fit h.near.symm)]

variable [WindowUp] [Weave]

abbrev loft_box (n : ℕ) (t : Row) := d.box n (d.loft t) (d.loft t)

theorem box_compare (hc : d.g.Close B C) (hd : d.g.Close B D) (w : d.w ≤ n) :
    (d.deep B).fixed _ (d.box n C D) ≤ (d.deep B).print _ (d.loft_box n) := by
  apply Page.hit_le_hit
  filter_upwards [d.reads_close (B := B) hc w,d.reads_close (B := B) hd le_rfl] with t l g
  change (d.site B t).sp ((d.base n).tensor d.stock) (d.box n C D) ≤
    (d.site B t).sp ((d.base n).tensor d.stock) (d.box n _ _)
  unfold box
  rw [Site.sp_tensor,Site.sp_tensor]
  exact Site.rect_mono _ _ _ ((d.valid _).lens_pair_sp l) ((d.valid _).lens_pair_sp g)

omit [WindowUp] [Weave] in
theorem Wnear : d.g.Near d.g.W d.g.W := by
  simpa only [shift_zero] using d.g.near_refl 0

variable [d.Stable]

theorem pred_compare (hc : d.g.Close B C) (hd : d.g.Close B D)
    (w : d.w ≤ n) {c} (clear : (d.duet n).Clear c) :
    (d.deep B).fixed _ (d.pred w c C D) ≤
      (d.deep B).print _ (fun t => d.pred w c (d.loft t) (d.loft t)) := by
  apply Page.print_push_mono (d.low_const _ _) _ (d.down_integral w)
  have sb := (d.fit d.Wnear).le
  have e := (d.strong_box (sb.trans (d.wider w)) sb).exact
    (strong_clear (d.duet_neutral n) clear) (d.deep B)
  apply le_trans _ e.inf.ge
  change (d.deep B).fixed _ (d.box n C D ⊓ c) ≤ _
  rw [Page.fixed_inf]
  exact inf_le_inf_right _ (d.box_compare hc hd w)

variable (m : d.M) [d.Visible]

abbrev loft_r (F : Set d.M) (t : Row) :=
  (d.reading m (d.loft t) (d.loft t)).cell F

theorem reading_compare (hc : d.g.Close B C) (hd : d.g.Close B D) (h : d.g.Near C D)
    (hf : MeasurableSet F) :
    (d.deep B).fixed _ ((d.reading m C D).cell F) ≤
      (d.deep B).print _ (d.loft_r m F) := by
  apply gap_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (gap_nonneg _ _)
  let δ := ε / 2 / B.mass
  obtain ⟨n,w,c,g,a⟩ := d.reading_approx m hf (show 0 < δ from div_pos (by positivity) B.mass_pos)
  rw [zero_add,show ε = B.mass * δ + B.mass * δ by unfold δ; field_simp [B.mass_pos.ne']; ring]
  refine (gap_triangle _ ((d.deep B).fixed _ (d.pred w c C D)) _).trans (add_le_add ?_ ?_)
  · exact (gap_le_rdist _ _).trans (((d.deep B).fixed _).rdist_le _ _ |>.trans
      (mul_le_mul_of_nonneg_left (a _ _ h) B.mass_pos.le))
  · refine (gap_mono_left (d.pred_compare hc hd w g) _).trans ?_
    refine (gap_le_rdist _ _).trans ?_
    exact ((d.strong_pred w d.Wnear g).toHorizontal.dist_print_le
      (d.strong_reading m d.Wnear hf).toHorizontal (d.deep B) high).trans
      (mul_le_mul_of_nonneg_left ((dist_comm ..).le.trans (a _ _ (d.g.near_refl _))) B.mass_pos.le)

theorem loft_disjoint (B) (hf : MeasurableSet F) :
    Disjoint ((d.deep B).print _ (d.loft_r m F))
      ((d.deep B).print _ (d.loft_r m Fᶜ)) := by
  have e := (d.strong_reading m d.Wnear hf).exact
    (d.strong_reading m d.Wnear hf.compl) (d.deep B)
  rw [disjoint_iff]
  apply e.inf.symm.trans
  suffices d.loft_r m F ⊓ d.loft_r m Fᶜ = ⊥ from
    (congrArg ((d.deep B).print _) this).trans (Page.print_bot ..)
  funext t
  simp [loft_r, ← PMeter.cell_inter _ hf hf.compl]

theorem reading_pair (h : d.g.Near C D) (hf : MeasurableSet F) :
    (d.reading m C D).cell F ⊔ (d.reading m C D).cell Fᶜ = d.box d.w C D := by
  rw [← PMeter.cell_union _ hf hf.compl, union_compl_self, PMeter.cell_univ, d.reading_carrier m h]

open Meter

omit [WindowUp] [Weave] in
private theorem binaryRestrict {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
    {a b x x' c y : α} (hd : Disjoint a b) (hy : Binary a b y) (hx : x ≤ a) (hx' : x' ≤ b)
    (hc : x ⊔ x' = c) : Binary x x' (c ⊓ y) := by
  let z := c ⊓ y
  have zc : z ≤ c := inf_le_left
  have zy : z ≤ y := inf_le_right
  have xc : x ≤ c := hc ▸ le_sup_left
  have p : (z ⊔ x') ⊓ x ≤ z := le_inf (inf_le_right.trans xc)
    ((inf_le_inf (sup_le_sup zy hx') hx).trans (by rw [hy.projection hd]; exact inf_le_left))
  apply Binary.of_le
  calc
    z ≤ (((z ⊔ x') ⊓ x) ⊔ x') ⊓ z := by
      rw [inf_sup_assoc_of_le _ le_sup_right,hc]; exact le_inf (le_inf le_sup_left zc) le_rfl
    _ = _ := sup_inf_assoc_of_le x' p
    _ ≤ _ := sup_le_sup (le_inf p inf_le_right) (inf_comm ..).le

omit [WindowUp] [Weave] [d.Stable] [d.Visible] in
theorem Page.binary_print {J : d.Page} {A : d.R.Bundle} {x x' y : Row → A.Cut}
    (hd : Disjoint (J.print A x) (J.print A x')) (hy : Binary x x' y) :
    Binary (J.print A x) (J.print A x') (J.print A y) ∧ J.Exact A y x := by
  have p : J.print A (y ⊓ x) ≤ J.print A x := J.print_mono A inf_le_right
  have q : J.print A (y ⊓ x') ≤ J.print A x' := J.print_mono A inf_le_right
  have e : J.Exact A (y ⊓ x) (y ⊓ x') := by
    unfold Exact
    apply le_antisymm (le_inf (J.print_mono A inf_le_left) (J.print_mono A inf_le_right))
    rw [(hd.mono p q).eq_bot]
    exact bot_le
  have s := e.sup
  rw [hy] at s
  constructor
  · rw [s]
    exact (Binary.of_le_left p).sup (Binary.of_le_right q)
  · unfold Exact
    rw [s,Binary.sup_inf_cancel hd p q]

abbrev shortPrint (B) := (d.deep B).print (d.duet d.w)
abbrev plate (B C D) := (d.deep B).fixed _ (d.box d.w C D)

def head (B C D) (F) :=
  d.plate B C D ⊓ (d.deep B).hit ((d.deep B).left _ d.stock (d.glowPanel B C F))
def tail (B C D) (F) :=
  d.plate B C D ⊓ (d.deep B).hit ((d.deep B).right d.stock _ (d.glowPanel B D F))

abbrev loft_first (F) (t : Row) := d.first (d.loft t) (d.loft t) F
abbrev loft_second (F) (t : Row) := d.second (d.loft t) (d.loft t) F

omit [d.Stable] [d.Visible] in
theorem head_loft (hc : d.g.Close B C) (hd : d.g.Close B D) (hf : MeasurableSet F) :
    d.head B C D F = d.plate B C D ⊓ d.shortPrint B (d.loft_first F) := by
  change _ ⊓ _ = _ ⊓ _
  unfold plate shortPrint
  change (d.deep B).print _ _ ⊓ _ = (d.deep B).print _ _ ⊓ _
  rw [Page.print, Page.print, ← Page.hit_inf, ← Page.hit_inf]
  apply Page.hit_eq_hit
  filter_upwards [d.glow_close (B := B) hc hf, d.reads_close (B := B) hd le_rfl] with t a r
  let s := d.site B t
  change s.sp _ (d.box d.w C D) ⊓ s.left _ _ (d.glowPanel B C F t)
    = s.sp _ _ ⊓ s.sp _ (d.first _ _ _)
  unfold box first
  rw [Site.sp_tensor, Site.sp_tensor, ← Site.rect_inf,
    inf_eq_left.mpr ((d.valid _).lens_pair_sp r), ← a]
  unfold Site.rect
  rw [inf_right_comm, ← InfHomClass.map_inf, inf_left_idem]

omit [d.Stable] [d.Visible] in
theorem tail_loft (hc : d.g.Close B C) (hd : d.g.Close B D) (hf : MeasurableSet F) :
    d.tail B C D F = d.plate B C D ⊓ d.shortPrint B (d.loft_second F) := by
  change _ ⊓ _ = _ ⊓ _
  unfold plate shortPrint
  change (d.deep B).print _ _ ⊓ _ = (d.deep B).print _ _ ⊓ _
  rw [Page.print, Page.print, ← Page.hit_inf, ← Page.hit_inf]
  apply Page.hit_eq_hit
  filter_upwards [d.glow_close (B := B) hd hf, d.reads_close (B := B) hc le_rfl] with t a r
  let s := d.site B t
  change s.sp _ (d.box d.w C D) ⊓ s.right _ _ (d.glowPanel B D F t)
    = s.sp _ _ ⊓ s.sp _ (d.second _ _ _)
  unfold box second
  rw [Site.sp_tensor, Site.sp_tensor, ← Site.rect_inf,
    inf_eq_left.mpr ((d.valid _).lens_pair_sp r), ← a]
  unfold Site.rect
  rw [inf_assoc, ← InfHomClass.map_inf, inf_left_idem]

theorem loft_split (hf : MeasurableSet F) (hg : MeasurableSet G) :
    Binary (d.loft_r m G) (d.loft_r m Gᶜ) (d.loft_second F) := by
  funext t
  exact d.knot_split m (d.g.near_refl _) hf hg

abbrev echoReading (B C D) (G) :=
  (d.deep B).fixed _ ((d.reading m C D).cell G)

variable (hc : d.g.Close B C) (hd : d.g.Close B D) (h : d.g.Near C D)
include hc hd h

theorem tail_split (hf : MeasurableSet F) (hg : MeasurableSet G) :
    Binary (d.echoReading m B C D G) (d.echoReading m B C D Gᶜ) (d.tail B C D F) := by
  rw [d.tail_loft hc hd hf]
  have dis := d.loft_disjoint m B hg
  apply binaryRestrict dis (Page.binary_print d dis (d.loft_split m hf hg)).1
    (d.reading_compare m hc hd h hg) (d.reading_compare m hc hd h hg.compl)
  unfold plate
  rw [← Page.fixed_sup,d.reading_pair m h hg]

theorem tail_enclosure (hf : MeasurableSet F) (hg : MeasurableSet G)
    {U} (u : IsOpen U) (enc : d.Encloses F G U) :
    d.tail B C D F ⊓ d.echoReading m B C D G ≤ d.head B C D (d.around m U) := by
  rw [d.tail_loft hc hd hf,d.head_loft hc hd (d.around_meas m u.measurableSet),inf_assoc]
  refine inf_le_inf le_rfl ((inf_le_inf le_rfl (d.reading_compare m hc hd h hg)).trans ?_)
  exact (Page.binary_print d (d.loft_disjoint m B hg) (d.loft_split m hf hg)).2.inf.ge.trans
    (Page.print_mono _ _ (fun t => d.knot m (d.g.near_refl _) hf hg u enc))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
