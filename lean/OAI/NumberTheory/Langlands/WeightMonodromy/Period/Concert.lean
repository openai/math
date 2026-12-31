module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Weighed
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Dust
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.RankWager.GlazeRank
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.PowerWager.GlazePower
import OAI.NumberTheory.Langlands.Extract

@[expose] public section

noncomputable section

/-!
# Moving the calibration state

The moves are properties between states (existence suffices),
simultaneous in all books by plain agreement. How invariants pass through:

* Switch sends Fresh to Calm and initial bounds to Cues.
* Crop (trim destination) preserves Calm. A Cue (or Heard bound)
  has its destination entries multiplied through the projection.
  Already won bounds persist when commuting with the crop.
* Dust the `auxIn` area while preserving Calm and Cues.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix

namespace Canvas

variable (C : Canvas)

lemma src_dst : Apart C.src C.dst := by intro _ _; simp
lemma src_tag : Apart C.src C.tag := by intro _ _; simp
lemma dst_tag : Apart C.dst C.tag := by intro _ _; simp
lemma src_veil (b n) : Apart C.src (C.veil b n) := by intro _ _; simp [veil]
lemma dst_veil (b n) : Apart C.dst (C.veil b n) := by intro _ _; simp [veil]
lemma veil_tag (b n) : Apart (C.veil b n) C.tag := by intro _ _; simp [veil]
lemma auxIn_dst : Apart C.auxIn C.dst := by intro _ _; simp
lemma auxIn_tag : Apart C.auxIn C.tag := by intro _ _; simp
lemma auxIn_veil (b n) : Apart C.auxIn (C.veil b n) := by intro _ _; simp [veil]

end Canvas

namespace Studio

variable {r : Run} {M : ℕ → Type} {s : Studio r M}
  {θ : r.Ship} {w : Window} {x y : s.S}

local notation "ι" => inc (R := s.R)
local notation "π" => prj (R := s.R)

private theorem dummy_split {b : Bool} {v : r.C.Ax → r.Tincture M b}
    (hv : Run.Solo v) (n) (g : r.Mime M) :
    CSplit (ι (r.C.veil b n) * s.post.motif v - ι r.C.tag * s.post.noteCol g) := by
  apply CSplit.of_mul (x := π (r.C.veil b n))
  rw [Matrix.mul_sub, prj_inc_assoc, (r.C.veil_tag _ _).prj_inc_assoc, sub_zero]
  exact s.post.motif_split _ hv

theorem tag_split {v : Matrix r.C.Tags Unit s.R} (hv : CSplit v)
    (c : Matrix r.C.Out Unit s.R) :
    CSplit (ι r.C.tag * v + ι r.C.dst * c) := by
  apply CSplit.of_mul (x := π r.C.tag)
  rwa [Matrix.mul_add, prj_inc_assoc, r.C.dst_tag.symm.prj_inc_assoc, add_zero]

section Switch

variable {u : (Matrix r.C.Out r.C.Out s.R)ˣ}

theorem Regular.switch (h : s.Regular) (hu : Plain s.post.proj u.val) (x : s.S) :
    ∃ y, ∀ θ, (s.book θ).Swaps r.C.src r.C.dst u x y := by
  obtain ⟨θ⟩ := (inferInstance : Nonempty r.Ship)
  obtain ⟨y, hs⟩ := (s.book θ).exists_swaps u r.C.src_dst x
  exact ⟨y, fun _ => (h.agree _ _).swaps r.C.src_dst hu hs⟩

variable (hs : (s.book θ).Swaps r.C.src r.C.dst u x y)
include hs

theorem Begins.switch {F : r.Play M} (hf : s.Begins θ x F) :
    s.Cue θ y (s.post.keyCol F.keys) (u.val * s.post.srcCol F.face F.k) := by
  refine ⟨s.post.keys_split F, ?_⟩
  rw [add_comm]
  rw [Begins, s.post.col_prelude] at hf
  refine hf.trans (hs.column r.C.src_dst _ _
    (r.C.src_tag.prj_inc_assoc _) (r.C.dst_tag.prj_inc_assoc _) ?_)
  rw [add_comm]
  exact tag_split (s.post.keys_split F) _

theorem Quiet.switch (hq : s.Quiet θ x) : s.Quiet θ y := by
  refine ⟨hq.tag.trans (hs.bystander_neg r.C.src_dst r.C.src_tag r.C.dst_tag),
    fun b n => (hq.mask_pos b n).trans (hs.bystander_pos r.C.src_dst
      (r.C.src_veil _ _) (r.C.dst_veil _ _)),
    fun b n => (hq.mask_neg b n).trans (hs.bystander_neg r.C.src_dst
      (r.C.src_veil _ _) (r.C.dst_veil _ _)), ?_⟩
  intro b v hv n g
  refine (hq.dummy hv n g).trans
    (hs.bystander_column r.C.src_dst (dummy_split hv n g) ?_ ?_)
  · rw [Matrix.mul_sub, (r.C.src_veil _ _).prj_inc_assoc, r.C.src_tag.prj_inc_assoc, sub_self]
  · rw [Matrix.mul_sub, (r.C.dst_veil _ _).prj_inc_assoc, r.C.dst_tag.prj_inc_assoc, sub_self]

/-- Positive spare axis transport if `u` intertwines a unit side map. -/
private theorem switch_spare (a : r.C.Ax ↪ r.C.Out)
    (v : Matrix r.C.Ax r.C.Ax s.R) (hv : IsUnit v)
    (he : u.val * ι a = ι a * v) :
    pairing x ((s.book θ).pos (box r.C.src (box a 1))) ≤
    pairing y ((s.book θ).pos (box r.C.dst (box a 1))) := by
  have hd := (split_inc (a.trans r.C.dst)).mul (CSplit.of_isUnit hv)
  have hd' : CSplit (ι r.C.dst * (u.val * ι a) + 0) := by
    rwa [add_zero, he, ← Matrix.mul_assoc, inc_mul_inc]
  have h := hs.column r.C.src_dst _ 0 (by simp) (by simp) hd'
  rw [add_zero, inc_mul_inc, add_zero, he, ← Matrix.mul_assoc, inc_mul_inc] at h
  obtain ⟨v', hv'⟩ := hv.exists_right_inv
  rw [(s.book θ).cpos_eq_of_mul hd.reg (split_inc (a.trans r.C.dst)).reg
      ⟨v', by rw [Matrix.mul_assoc, hv', Matrix.mul_one]⟩ ⟨_, rfl⟩,
    (s.book θ).cpos_inc, (s.book θ).cpos_inc] at h
  rwa [box_box, box_box, ← zone_eq, ← zone_eq]

theorem Fresh.switch (hf : s.Fresh θ x)
    (v : Matrix r.C.Ax r.C.Ax s.R) (hv : IsUnit v)
    (he : u.val * ι (r.C.out true) = ι (r.C.out true) * v) :
    s.CalmAt θ y where
  charged := {
    energy := (pow_le_pow_left₀ dist_nonneg hs.radius _).trans hf.energy
    neg := (le_add_of_le_of_nonneg hf.neg hf.dst).trans (hs.negative_dst r.C.src_dst)
  }
  quiet := hf.quiet.switch hs
  spare hr := (hf.spare hr).trans (switch_spare hs _ v hv he)

end Switch

/-- One trimming step, defined in all layouts at once. -/
def Cuts (s : Studio r M) (c : r.Crop) (x y : s.S) : Prop :=
  ∀ θ, Trims (s.book θ) r.C.dst (s.post.crop c) x y

theorem Regular.cut (h : s.Regular) (c : r.Crop) (x : s.S) :
    ∃ y, s.Cuts c x y := by
  obtain ⟨θ⟩ := (inferInstance : Nonempty r.Ship)
  obtain ⟨y, ht⟩ := exists_trims (s.book θ) r.C.dst (s.post.crop_idem c) x
  exact ⟨y, fun _ => (h.agree _ _).trims (s.post.crop_plain c) ht⟩

section Cut

variable {c : r.Crop} (hc : s.Cuts c x y)
include hc

theorem Quiet.cut (h : s.Quiet θ x) : s.Quiet θ y where
  tag := h.tag.trans ((hc θ).bystander_neg r.C.dst_tag)
  mask_pos b n := (h.mask_pos b n).trans ((hc θ).bystander_pos (r.C.dst_veil _ _))
  mask_neg b n := (h.mask_neg b n).trans ((hc θ).bystander_neg (r.C.dst_veil _ _))
  dummy hv n g := (h.dummy hv n g).trans
    ((hc θ).bystander_col (dummy_split hv n g) (by
      rw [Matrix.mul_sub, (r.C.dst_veil _ _).prj_inc_assoc, r.C.dst_tag.prj_inc_assoc, sub_self]))

theorem CalmAt.cut (h : s.CalmAt θ x) : s.CalmAt θ y where
  charged := {
    energy := (pow_le_pow_left₀ dist_nonneg (hc θ).trip.radius _).trans h.charged.energy
    neg := h.charged.neg.trans (hc θ).neg_dst
  }
  quiet := h.quiet.cut hc
  spare hr := (h.spare hr).trans
    ((hc θ).pos_dst (IsIdempotentElem.one.map _) (s.post.spare_crop_commute c))

theorem Calm.cut (h : s.Calm w x) : s.Calm w y :=
  fun _ hd => (h _ hd).cut hc

theorem Cue.cut {v t} (h : s.Cue θ x v t) :
    s.Cue θ y v (s.post.crop c * t) :=
  ⟨h.split, h.bound.trans ((hc θ).column r.C.dst_tag.symm h.split _)⟩

theorem Heard.cut {C} (h : s.Heard θ x C) :
    s.Heard θ y (s.post.crop c * C) :=
  le_trans h ((hc θ).positive_graph r.C.dst_tag.symm C)

theorem Won.cut {e} (h : s.Won θ x e) (he : IsIdempotentElem e)
    (comm : Commute e (s.post.crop c)) : s.Won θ y e :=
  le_trans h ((hc θ).pos_dst he comm)

theorem Won.prize_cut (h : s.Won θ x s.post.prize) :
    s.Won θ y s.post.prize :=
  h.cut hc s.post.prize_idem (s.post.prize_crop_commute c)

end Cut

theorem Regular.dust (h : s.Regular) (x : s.S) :
    ∃ y, ∀ θ, Dusted s.post.proj (s.book θ) r.C.auxIn x y := by
  obtain ⟨θ⟩ := (inferInstance : Nonempty r.Ship)
  obtain ⟨y, hd⟩ := exists_dusted s.post.proj (s.book θ) r.C.auxIn x
  exact ⟨y, fun _ => (h.agree _ _).dusted hd⟩

variable (hd : Dusted s.post.proj (s.book θ) r.C.auxIn x y)
include hd

theorem Quiet.dust (h : s.Quiet θ x) : s.Quiet θ y where
  tag := h.tag.trans (hd.neg_zone r.C.auxIn_tag)
  mask_pos b n := (h.mask_pos b n).trans (hd.pos_zone (r.C.auxIn_veil _ _))
  mask_neg b n := (h.mask_neg b n).trans (hd.neg_zone (r.C.auxIn_veil _ _))
  dummy hv n g := (h.dummy hv n g).trans
    (hd.column (dummy_split hv n g) (by
      rw [Matrix.mul_sub, (r.C.auxIn_veil _ _).prj_inc_assoc, r.C.auxIn_tag.prj_inc_assoc,
        sub_self]))

theorem CalmAt.dust (h : s.CalmAt θ x) : s.CalmAt θ y where
  charged := {
    energy := (pow_le_pow_left₀ dist_nonneg hd.radius _).trans h.charged.energy
    neg := h.charged.neg.trans (hd.neg_zone r.C.auxIn_dst)
  }
  quiet := h.quiet.dust hd
  spare hr := (h.spare hr).trans (hd.pos_box r.C.auxIn_dst (IsIdempotentElem.one.map _))

theorem Cue.dust {v t} (h : s.Cue θ x v t) : s.Cue θ y v t :=
  ⟨h.split, h.bound.trans
    (hd.column (tag_split h.split _) (by
      rw [Matrix.mul_add, r.C.auxIn_tag.prj_inc_assoc, r.C.auxIn_dst.prj_inc_assoc, add_zero]))⟩

end Studio

end OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-!
# Winning an output block

Apply abstract masked extraction, using a graph bound (`Heard`) for each
layout in the choir. Tag coefficients from a dummy are composed with each
graph; we require the resulting destination vectors to be images of mask
profiles by one common plain matrix hitting the block.

There is also a single-column version in one layout, not requiring plain
matrix.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio

open PageMatrix

variable {r : Run} {M : ℕ → Type} {s : Studio r M}
  {x : s.S} {w : Window} {τ : r.Ship}

local notation "ι" => inc (R := s.R)

/-- If cues cover all tag columns of a matrix at one layout,
we get the whole positive graph bound. -/
theorem heard_of_cues (C : Matrix r.C.Out r.C.Tags s.R)
    (h : ∀ j, s.Cue τ x (ι (cell j)) (C * ι (cell j))) :
    s.Heard τ x C := by
  refine le_trans (Finset.sum_nonneg fun j _ => ?_)
    ((s.book τ).sum_pairing_cpos x (r.C.dst_tag.symm.split_graph C))
  rw [graph, Matrix.add_mul, Matrix.mul_assoc]
  exact (h j).bound

private theorem veil_pairwise (c : Canvas) (b : Bool) :
    Pairwise (fun n n' => Apart (c.veil b n) (c.veil b n')) := by
  intro n n' hn _ _
  simp [Canvas.veil, hn]

variable {b : Bool} {θ : r.C.Ax → r.Ship} {v : r.C.Ax → r.C.Ax → r.Tincture M b}

/-- Multi-layout extraction. -/
theorem Choir.win (hc : s.Choir w θ v)
    (reg : s.Regular) (loud : r.c.Loud) (calm : s.Calm w x)
    (C : r.C.Ax → Matrix r.C.Out r.C.Tags s.R)
    (heard : ∀ i, s.Heard (θ i) x (C i))
    {L : Matrix r.C.Out r.C.Ax s.R}
    (eq : ∀ i, ∃ g, C i * s.post.noteCol g = L * s.post.motif (v i))
    {e} (hits : Hits L e)
    (dock : r.Docked w τ)
    (agree : Plain s.post.proj L ∨ ∀ i, θ i = τ) :
    s.Won τ x e := by
  have here := calm _ dock
  refine (s.book τ).extract (reg.norm _) (r.C.veil b)
    (veil_pairwise _ _) (fun n => (r.C.dst_veil b n).symm)
    hits here.charged.energy (here.quiet.mask_pos b) (here.quiet.mask_neg b) ?_
    r.c.leak_pos.le (by simpa using loud.pos) (by simpa using loud.big)
  intro n
  have apart := (r.C.dst_veil b n).symm
  refine (s.book τ).graph_bound (fun i => s.book (θ i)) (reg.norm _) (fun _ => reg.norm _)
    apart (fun _ => (reg.agree _ _).pzone _) (fun _ => (reg.agree _ _).nzone _)
    (fun i => ?_) _ (fun i => s.post.motif_split _ (hc.solo i)) (hc.cost n) ?_
  · rcases agree with h | h
    · exact (reg.agree _ _).graph apart h
    · rw [h]
  · intro i
    have quiet := (calm _ (hc.dock i)).quiet
    obtain ⟨g, hg⟩ := eq i
    exact (s.book (θ i)).compose_bound (r.C.veil_tag b n).symm r.C.dst_tag.symm apart
      hg (s.post.motif_split _ (hc.solo i)) (heard i) quiet.tag
      (quiet.dummy (hc.solo i) n g)

/-- Convenient form: common choice of tag coefficients; map targets
one side. -/
theorem Choir.win_side (hc : s.Choir w θ v)
    (reg : s.Regular) (loud : r.c.Loud) (calm : s.Calm w x)
    (C : r.C.Ax → Matrix r.C.Out r.C.Tags s.R)
    (heard : ∀ i, s.Heard (θ i) x (C i))
    (L : Matrix r.C.Ax r.C.Ax s.R) (plain : Plain s.post.proj L)
    (g : r.Mime M)
    (eq : ∀ i, C i * s.post.noteCol g =
      ι (r.C.out b) * (L * s.post.motif (v i)))
    {e} (hits : Hits L e)
    (dock : r.Docked w τ) :
    s.Won τ x (box (r.C.out b) e) := by
  refine hc.win reg loud calm C heard ?_ (hits.out (r.C.out b)) dock
    (.inl ((Plain.inc _).mul plain))
  exact fun i => ⟨g, by rw [eq, Matrix.mul_assoc]⟩

/-- Standard basis is automatically priced in one layout. -/
theorem Regular.strike (reg : s.Regular) (dock : r.Docked w τ) (b) :
    s.Choir w (fun _ => τ) (r.strike M b) := by
  refine ⟨fun _ => dock, r.solo_strike M b, fun n z => ?_⟩
  simp only [Postal.motif_strike]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((s.book τ).sum_pairing_cpos z (split_inc _)) (by norm_num)) ?_
  rw [← (s.book τ).cpos_size (reg.norm _) (r.C.veil b n)
    (split_inc (r.C.veil b n))]
  set z' := (s.book τ).cpos (ι (r.C.veil b n))
  unfold pairing
  linear_combination sq_nonneg (dist z z')

/-- In one layout, one column is enough: take a mask standard basis,
the given tag coefficients at one coordinate, zero at the rest. -/
theorem Heard.win (reg : s.Regular) (loud : r.c.Loud) (calm : s.Calm w x)
    (dock : r.Docked w τ)
    {C} (h : s.Heard τ x C)
    (u : Matrix r.C.Tags Unit s.R) (hu : ∀ i j, u i j ∈ s.post.prints)
    {e} (hits : Hits (C * u) e) :
    s.Won τ x e := by
  let z : Fin r.P.d := ⟨0, r.P.d_pos⟩
  let k : r.C.Ax := (z,z)
  refine (reg.strike dock false).win reg loud calm _ (fun _ => h) ?_
    (hits.mul_right (prj_inc (cell k))) dock (.inr (fun _ => rfl))
  intro i
  rw [Postal.motif_strike, Matrix.mul_assoc]
  by_cases he : k = i
  · obtain ⟨g,hg⟩ := s.post.noteCol_exists u hu
    exact ⟨g, by rw [hg, he, prj_inc, Matrix.mul_one]⟩
  · obtain ⟨g,hg⟩ := s.post.noteCol_exists 0 (fun _ _ => s.post.prints.zero_mem)
    have apart : Apart (cell k) (cell i) := fun _ _ => he
    exact ⟨g, by rw [hg, apart.prj_inc, Matrix.mul_zero, Matrix.mul_zero]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio

/-!
# Final concert

Apply calibration at its last stage. We have a state with the usual
bounds, the initial prize (first monodromy suffix), and graph bounds
for chosen faces on each side forming a choir. Then:

* For a rank wager, crop to image pane on one side and cokernel pane on
  the other. Extract image using polynomial tag coefficients.
  Crop to cokernel only; extract that pane using tag zero.
* For a power wager, extract a prefix shard even from just one face,
  using meridian tag coefficients.
  Crop to coinvariant suffix; extract that pane using tag zero.

Finish by the endgame charge comparison.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio

open OpMat PageMatrix

variable {r : Run} {M : ℕ → Type}

structure Concert (s : Studio r M) (z : Glaze s.post) (x : s.S) : Prop where
  calm : s.Calm .third x
  prize (θ) (dock : r.Docked .third θ) : s.Won θ x s.post.prize
  music (b) (want : b = false ∨ r.c.rank = true) :
    ∃ (θ : r.C.Ax → r.Ship) (g : r.C.Ax → r.Face M),
      s.Choir .third θ (fun i => r.pose b (g i)) ∧
      ∀ i, s.Heard (θ i) x (z.song (g i))

namespace Concert

variable {s : Studio r M} {z : Glaze s.post} {x : s.S} (reg : s.Regular)

include reg in
private theorem prefix_mass (τ i) :
    (s.book τ).rk (Matrix.single i i (1-s.post.fringe)) = r.c.ε := by
  have single (a : s.R) : box (cell i) (knob a) = Matrix.single i i a := by
    rw [box_eq', paste_cell, knob_apply]
  have h := ((SubIdem.one s.post.fringe_idem).map knob).map (box (cell i))
  rw [← single, map_sub, map_sub, (s.book τ).rk_sub h, single, single,
    reg.norm τ i, Postal.fringe, reg.suffix_rk]
  ring

private theorem hasAxis (r : Run) : Nonempty r.C.Ax :=
  ⟨(⟨0, r.P.d_pos⟩, ⟨0, r.P.d_pos⟩)⟩

variable (loud : r.c.Loud)
include reg loud

private theorem win_tap {b : Bool} {θ : r.C.Ax → r.Ship} {g : r.C.Ax → r.Face M}
    {I : Finset (Fin r.C.d)} (hi : I ⊆ (r.P.sheet b).co)
    (want : b = false ∨ r.c.rank = true) (calm : s.Calm .third x)
    (choir : s.Choir .third θ (fun i => r.pose b (g i)))
    (heard : ∀ i, s.Heard (θ i) x (box (r.C.out b) (pane I s.post.fringe) * z.song (g i)))
    {τ} (dock : r.Docked .third τ) :
    s.Won τ x (box (r.C.out b) (pane I s.post.fringe)) :=
  choir.win_side reg loud calm _ heard _
    ((Plain.pane _ (s.post.proj_hi ..)).mul (z.L_plain b)) _
    (fun _ => z.tap_zero _ hi want) (z.pane_hits I b) dock

/-- Rules out the rank wager. -/
theorem rank (h : s.Concert z x) (w : RankWager r) : False := by
  obtain ⟨θ, g, choir, heard⟩ := h.music w.b (.inr w.rank)
  obtain ⟨j⟩ := hasAxis r
  let τ := θ j
  have dock : r.Docked .third τ := choir.dock j

  obtain ⟨y, cut⟩ := reg.cut w.crop x
  have win : s.Won τ y (box (r.C.out w.b) (pane (w.I w.b) 1)) :=
    choir.win_side reg loud (h.calm.cut cut) _ (fun i => (heard i).cut cut)
      _ (w.plain z _) _ (fun _ => w.combine_crop z _) (w.hits z _) dock

  obtain ⟨θ', g', choir', heard'⟩ := h.music (!w.b) (.inr w.rank)
  obtain ⟨t, cut'⟩ := reg.cut w.tailCrop y
  have calm := (h.calm.cut cut).cut cut'
  have win' : s.Won τ t (box (r.C.out (!w.b)) (pane w.J s.post.fringe)) := by
    refine win_tap reg loud (z := z) w.J_sub (.inr w.rank) calm choir' (fun i => ?_) dock
    rw [← w.tail_crop, Matrix.mul_assoc]
    exact ((heard' i).cut cut).cut cut'

  have final_win := win.cut cut' ((pane_idem _ .one).map _)
    (s.post.crop_commute _ _ _ (Commute.one_left _))
  have prize := ((h.prize τ dock).prize_cut cut).prize_cut cut'
  unfold Postal.prize at prize
  rw [Postal.fringe, s.post.hi_rank w.rank] at prize win'
  exact (calm _ dock).charged.end_rank (reg.norm _) w.rank (w.sub _) w.J_sub
    prize final_win win' w.gap

/-- Rules out the power wager. -/
theorem power (h : s.Concert z x) (w : PowerWager r)
    (lift : w.Lifts s.post) : False := by
  obtain ⟨θ, g, choir, heard⟩ := h.music false (.inl rfl)
  obtain ⟨j⟩ := hasAxis r
  let τ := θ j
  have dock : r.Docked .third τ := choir.dock j
  obtain ⟨e, t, sub, print_t, hits, mass⟩ :=
    w.shard z (g j) lift (s.book τ) (.tag 0)
  rw [prefix_mass reg] at mass
  have win : s.Won τ x (box (r.C.out false) e) :=
    (heard j).win reg loud h.calm dock t print_t hits

  obtain ⟨y, cut⟩ := reg.cut r.finalCrop x
  have calm := h.calm.cut cut
  have co : s.Won τ y (box (r.C.out false) (pane r.P.first.co s.post.fringe)) := by
    refine win_tap reg loud (z := z) (fun _ h => h) (.inl rfl) calm choir (fun i => ?_) dock
    rw [← s.post.crop_final]
    exact (heard i).cut cut
  have final_win : s.Won τ y (box (r.C.out false) e) := by
    refine win.cut cut (sub.left.map _) ?_
    rw [s.post.crop_final]
    exact ((pane_orth _ _ (SubIdem.one s.post.fringe_idem).orth.symm).of_sub sub).commute.map _
  exact (calm _ dock).charged.end_power (reg.norm _) w.rank s.post.fringe_idem
    (reg.suffix_rk _) sub mass ((calm _ dock).spare w.rank)
    ((h.prize τ dock).prize_cut cut) co final_win

end Concert

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio
