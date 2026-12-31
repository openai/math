module
public import OAI.NumberTheory.Langlands.LatticeModifications.BT
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strip paths at large offsets

The scalar part of micro:constant/micro:full for the first limit. The
lattices occur as endpoints of strip windows. A coherence condition at
stationary offsets, and window length linear in the limit, suffice;
bounded changes of both the floor and the prices preserve this behavior.
The lemmas here use no geometry of the rates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ] {m x y : Λ} {a b : ℝ}

lemma clip_shift_shift (x y : Λ) (c w : ℝ) :
    clip (shift x c) (shift y c) w = clip x y w := by
  rcases le_total 0 w with hw | hw
  · unfold clip
    rw [lower_eq_shift _ hw,lower_eq_shift _ hw,shift_shift,add_comm,← shift_shift,
      gap_shift_shift,gap_shift_shift]
  · simp [clip,lower_nonpos hw]

lemma clip_shift_fee {M N X Y : Λ} (hx : shift M a ≤ N)
    (hy : shift Y b ≤ X) (w : ℝ) :
    clip M (shift X (-b-a)) w ≤ clip N Y w := by
  rw [← clip_shift_shift _ _ a w, shift_shift, sub_add_cancel]
  exact (clip_mono_left hx _ w).trans (clip_anti_right (shift_le_iff.mp hy) ..)

lemma clip_layer (ha : 0 ≤ a) (hy : y ≤ m) (he : m ⊓ shift y a = x) :
    clip m y a = gap x y := by
  subst x
  rw [clip,lower_eq_shift _ ha,gap_shift_left,neg_neg,gap,gap,gap]
  rw [inf_eq_right.mpr hy,inf_eq_right.mpr (le_inf hy (le_shift y ha)),sub_sub_sub_cancel_left]

variable {ι : Type*} {R : ι → Type*} [∀ i, Lattice (R i)] [∀ i, Ranked (R i)] [∀ i, BT (R i)]

/-- Coherence at stationary offsets. -/
structure Tape (l : Filter ι) (M : ∀ i, R i) (D : ∀ i, ℝ → R i) : Prop where
  chop (s t : ℝ) : s ≤ t → ∀ᶠ i in l, M i ⊓ shift (D i t) (t-s) = D i s

/-- Linear growth in the offset after dividing by the meter. -/
structure Plays (l : Filter ι) (M : ∀ i, R i) (D : ∀ i, ℝ → R i)
    (m : ι → ℝ) (r : ℝ) : Prop extends Tape l M D where
  pos : ∀ᶠ i in l, 0 < m i
  lengths (s t : ℝ) : s ≤ t →
    Tendsto (fun i => gap (D i s) (D i t) / m i) l (𝓝 ((t-s)*r))

variable {l : Filter ι} {M N : ∀ i, R i} {D E : ∀ i, ℝ → R i} {μ : ι → ℝ} {r s t : ℝ}

theorem Tape.le (h : Tape l M D) (s : ℝ) : ∀ᶠ i in l, D i s ≤ M i :=
  (h.chop s s le_rfl).mono fun _ he => he.ge.trans inf_le_left

theorem Tape.anti (h : Tape l M D) (hst : s ≤ t) : ∀ᶠ i in l, D i t ≤ D i s := by
  filter_upwards [h.le t,h.chop s t hst] with _ ht he
    using (le_inf ht (le_shift _ (sub_nonneg.mpr hst))).trans he.le

theorem Tape.cost (h : Tape l M D) (hst : s ≤ t) :
    ∀ᶠ i in l, clip (M i) (D i t) (t-s) = gap (D i s) (D i t) := by
  filter_upwards [h.le t,h.chop s t hst] with _ ht he
    using clip_layer (sub_nonneg.mpr hst) ht he

theorem Tape.compare (h : Tape l M D) {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ᶠ i in l, shift (M i) (-c) ≤ N i)
    (he : ∀ t, ∀ᶠ i in l, shift (E i t) (-c) ≤ D i t)
    (s t : ℝ) (hd : t - s = 2*c) (w : ℝ) :
    ∀ᶠ i in l, clip (M i) (D i s) w ≤ clip (N i) (E i t) w := by
  have hst : s ≤ t := by rw [← sub_nonneg,hd]; positivity
  filter_upwards [hm,he t,h.chop s t hst] with _ hm he hq
  rw [← hq, clip_inf_self,hd,show 2*c = - -c - -c by ring]
  exact clip_shift_fee hm he _

theorem Plays.tendsto_clip (h : Plays l M D μ r) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    Tendsto (fun i => clip (M i) (D i t) w / μ i) l (𝓝 (w*r)) := by
  rw [← sub_sub_cancel t w]
  refine (h.lengths _ _ (sub_le_self t hw)).congr' ?_
  filter_upwards [h.cost (sub_le_self t hw)] with _ he using (congrArg (· / _) he).symm

theorem Plays.change (h : Plays l M D μ r) (g : Tape l N E)
    {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ᶠ i in l, shift (M i) (-c) ≤ N i)
    (hn : ∀ᶠ i in l, shift (N i) (-c) ≤ M i)
    (hd : ∀ t, ∀ᶠ i in l, shift (D i t) (-c) ≤ E i t)
    (he : ∀ t, ∀ᶠ i in l, shift (E i t) (-c) ≤ D i t) :
    Plays l N E μ r := by
  refine ⟨g,h.pos,?_⟩
  intro s t hst
  have hw := sub_nonneg.mpr hst
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.tendsto_clip (t-2*c) hw) (h.tendsto_clip (t+2*c) hw) ?_ ?_
  · filter_upwards [h.pos, g.cost hst,h.compare hc hm he (t-2*c) t (by ring) (t-s)]
      with _ hp hs hle using div_le_div_of_nonneg_right (hle.trans_eq hs) hp.le
  · filter_upwards [h.pos, g.cost hst,g.compare hc hn hd t (t+2*c) (by ring) (t-s)]
      with _ hp hs hle using div_le_div_of_nonneg_right (hs.ge.trans hle) hp.le

theorem Tape.inter (h : Tape l M D) (hst : s ≤ t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ᶠ i in l, D i s ⊓ shift (D i (t+w)) w = D i t := by
  filter_upwards [h.le s,h.anti hst,h.chop t _ (le_add_of_nonneg_right hw)]
    with i hs ha he
  rw [add_sub_cancel_left] at he
  rw [← inf_eq_left.mpr hs,inf_assoc,he,inf_eq_right.mpr ha]

/-- The width u prism starting w units later is filled up to negligible
length by shifting the original prism. -/
theorem Plays.fill (h : Plays l M D μ r)
    (s : ℝ) {w u : ℝ} (hw : 0 ≤ w) (hu : 0 ≤ u) :
    Tendsto (fun i => gap (D i (s+w)) (shift (D i s) (-w) ⊔ D i (s+w+u)) / μ i)
      l (𝓝 0) := by
  have hs : s ≤ s+u := le_add_of_nonneg_right hu
  have hs' : s+w ≤ s+w+u := le_add_of_nonneg_right hu
  have ht := (h.lengths _ _ hs').sub (h.lengths _ _ hs)
  rw [add_sub_cancel_left,add_sub_cancel_left,sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [h.anti hs,h.anti hs',h.inter hs hw,
    h.chop s _ (le_add_of_nonneg_right hw)] with i ha ha' he he'
  rw [add_right_comm s u w] at he
  rw [add_sub_cancel_left] at he'
  have hg : gap (D i s) (D i (s+u)) = gap (shift (D i s) (-w)) (D i (s+w+u)) := by
    rw [gap_shift_left, neg_neg, gap,gap,inf_eq_right.mpr ha,he]
  have hz : shift (D i s) (-w) ≤ D i (s+w) := by
    rw [shift_le_iff,neg_neg,← he']
    exact inf_le_right
  rw [hg,← sub_div, gap_eq,gap_eq,gap_eq,← sup_assoc,sup_eq_left.mpr hz,
    sub_sub_sub_cancel_right]

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
