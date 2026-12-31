module

public import OAI.NumberTheory.Langlands.BF.Drag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Pool.Fill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
import OAI.NumberTheory.Langlands.Tension

/-!
# Literal arrows on a complete local model

Continue an arrow to all parameter values on the pool, by
thinness. It is uniformly continuous in the parameter, in
each window macroscopic rank distance (drag). Its graphs
give the paint continuation, hence play as required.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter BL BF Set
open scoped Ac

namespace BF

variable {C : Ac} [Abel C] [Tau C] [Measured C]
  {A B : FB C}

theorem drag_limit (L : BL A) (M : BL B)
    {f g : Mor (bd C A) (bd C B)}
    {ι : Type*} {l m : Filter ι} [l.NeBot] [m.NeBot]
    {s t} (hs : Drifts l s f) (ht : Drifts m t g)
    {b} (h : ∀ᶠ i in l ×ˢ m, drag L M (s i.1) (t i.2) ≤ b) :
    drag L M f g ≤ b := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨⟨i, j⟩, hi, hj, hij⟩ :=
    ((tendsto_fst.eventually (hs L M _ (half_pos he))).and
      ((tendsto_snd.eventually (ht L M _ (half_pos he))).and h)).exists
  dsimp only at hi hj hij
  rw [drag_symm] at hi
  linarith [drag_triangle L M f (s i) g, drag_triangle L M (s i) (t j) g]

end BF

namespace ArithmeticIntersections.Reel

variable {C : Ac.{0}} [Abel C] [Measured C]
  {p : ℕ} [Fact p.Prime] {X Y : Block}

def Fountain.rate (F : Fountain p X Y) (a : PosReal) (r s : ℝ) : ℝ :=
  max (a * (r + F.cost - s)) 0

lemma Fountain.slow (F : Fountain p X Y) (a : PosReal) (r s : ℝ)
    (c : F.Clean) {ε} (hε : 0 < ε) :
    ∃ δ > 0, ∃ η, F.Thin δ (s - r) η ∧ F.rate a r s * η ≤ ε := by
  have h : 0 < F.rate a r s + 1 := by unfold rate; positivity
  obtain ⟨δ, hδ, k⟩ := c.thins (s - r) _ (div_pos hε h)
  refine ⟨δ, hδ, _, k, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ h]
  linarith

namespace Shelf

section

variable [Tau C] (d : Shelf p (BF C))

/-- Scalar lattice, in scale-relative units. -/
abbrev level (a : PosReal) (X : Block) (r : ℝ) : BL (d.obj a X) :=
  (base _).move (a * r)

variable (a : PosReal) (F : Fountain p X Y)

abbrev blueArrow (x : F.Space) := d.arrow a (F.entry x).pull

structure Rest (x : F.Space) (f) : Prop where
  drifts : Drifts (F.fromBlue x) (d.blueArrow a F) f
  bound : Bound f (a * F.cost)

open Classical in
def project (x : F.Space) : Mor (bd C (d.obj a X)) (bd C (d.obj a Y)) :=
  if h : ∃ f, d.Rest a F x f then h.choose else 0

lemma project_bound (x) : Bound (d.project a F x) (a * F.cost) := by
  unfold project
  split
  next h => exact h.choose_spec.bound
  exact bound_zero ..

variable {d F}

namespace Ready

variable (h : d.Ready) (c : F.Clean) {x y : F.Space}
include h c

lemma blue_drag {δ η r s} (k : F.Thin δ (s - r) η)
    (hx : x ∈ F.blue) (hy : y ∈ F.blue) (i : F.sep x y ≤ δ) :
    drag (d.level a X r) (d.level a Y s) (d.blueArrow a F x) (d.blueArrow a F y) ≤
      F.rate a r s * η := by
  obtain ⟨Z, L, R, hz, l, bl, t, bt, be⟩ := k.factor c hy hx i
  have u := h.through a ((c.entry_small hx).sub (c.entry_small hy)) l t r s bl bt be
  rw [arrow, (h.law a).sub (c.entry_small hx) (c.entry_small hy), add_zero] at u
  exact u.trans (mul_le_mul_of_nonneg_left hz (le_max_right ..))

variable [LengthComplete C]

lemma project_rest (hx : x ∈ F.valid) : d.Rest a F x (d.project a F x) := by
  have := c.toClear.neBot hx
  suffices i : ∃ f, d.Rest a F x f by
    rw [project, dite_eq_left i]
    exact i.choose_spec
  have b : ∀ᶠ y in F.fromBlue x, Bound (d.blueArrow a F y) (a * F.cost) :=
    Pool.fromBlue_mem.mono fun _ hy => h.bound a (c.entry_small hy) (c.entry_bound hy)
  refine (drifts_of_test b ?_).imp (fun _ e => ⟨e.2, e.1⟩)
  intro t _ ε he
  obtain ⟨δ, hδ, η, k, ke⟩ := F.slow a 0 ((a * F.cost - t) / a) c he
  filter_upwards [c.toClear.close hδ ((c.self x).trans_le hδ.le)] with _ ⟨hx, hy, i⟩
  simpa [level, mul_div_cancel₀ _ a.prop.ne'] using (h.blue_drag a c k hx hy i).trans ke

lemma project_blue (hx : x ∈ F.blue) :
    d.project a F x = d.blueArrow a F x := by
  have m := (h.project_rest a c (c.subset hx)).drifts
  symm
  refine drag_separates _ _ fun L M =>
    le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (drag_nonneg ..)
  rw [zero_add]
  exact mem_pure.mp ((c.toClear.pure_le hx) (m L M ε he))

lemma project_drag {δ η r s} (hδ : 0 < δ) (k : F.Thin δ (s - r) η)
    (hx : x ∈ F.valid) (hy : y ∈ F.valid) (i : F.sep x y ≤ δ) :
    drag (d.level a X r) (d.level a Y s) (d.project a F x) (d.project a F y) ≤
      F.rate a r s * η := by
  have := c.toClear.neBot hx
  have := c.toClear.neBot hy
  refine drag_limit _ _ (h.project_rest a c hx).drifts (h.project_rest a c hy).drifts ?_
  exact (c.toClear.close hδ i).mono fun _ m => h.blue_drag a c k m.1 m.2.1 m.2.2

end Ready

namespace Ready

variable (h : d.Ready) (r : Request p)

/-- Local paint: graph on the two axes. -/
def wet (x : r.f.Space) : BL (d.carrier r) :=
  act (h.axis r.a r.X r.Y).symm
    (act (bshear (d.project r.a r.f x))
      ((d.level r.a r.X r.r).sum (d.level r.a r.Y r.s)))

lemma axis_wet (x) :
    act (h.axis r.a r.X r.Y) (h.wet r x) =
      act (bshear (d.project r.a r.f x))
        ((d.level r.a r.X r.r).sum (d.level r.a r.Y r.s)) :=
  act_act_symm ..

lemma wet_rank (x) : rk (h.wet r x) = r.value := by
  change (len C).bRank _ = _
  erw [← (len C).bRank_act_of_base (h.axis_base r.a r.X r.Y),
    h.axis_wet, Length.bRank_act_shear, Length.bRank_sum]
  unfold level Request.value
  rw [Length.bRank_move, Length.bRank_move, Length.bRank_base, Length.bRank_base, h.win, h.win]
  ring

lemma wet_gap (x y) :
    gap (h.wet r x) (h.wet r y) =
      drag (d.level r.a r.X r.r) (d.level r.a r.Y r.s)
        (d.project r.a r.f x) (d.project r.a r.f y) := by
  rw [wet, wet, gap_eq_bGap, drag_eq]
  exact bGap_act ..

variable [LengthComplete C] {r} (c : r.f.Clean) {x : r.f.Space}
include c

lemma wet_blue (hx : x ∈ r.f.blue) :
    h.wet r x = d.dry r x := by
  apply (act (h.axis r.a r.X r.Y)).injective
  rw [h.axis_wet, h.project_blue _ c hx, dry,
    h.imprint_eq _ (Request.good_frame c hx) (Request.bound_frame c hx)]
  exact (h.axis_frame _ (c.entry_small hx) ..).symm

lemma wet_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ r.f.valid, ∀ y ∈ r.f.valid,
      r.f.sep x y ≤ δ → gap (h.wet r x) (h.wet r y) ≤ ε := by
  obtain ⟨δ, hδ, _, k, i⟩ := r.f.slow r.a r.r r.s c he
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy e
  rw [h.wet_gap]
  exact (h.project_drag r.a c hδ k hx hy e).trans i

lemma wet_mem (hx : x ∈ r.f.valid) :
    h.wet r x ∈ Icc (shift (base _) (-r.fee)) (shift (base _) r.fee) := by
  let L : BL (d.carrier r) := shift (base _) (-r.fee)
  let M : BL (d.carrier r) := shift (base _) r.fee
  have b (ε) (he : 0 < ε) :
      gap L (h.wet r x) ≤ ε ∧ gap (h.wet r x) M ≤ ε := by
    obtain ⟨δ, hδ, u⟩ := h.wet_uniform c he
    obtain ⟨y, hy, i⟩ := c.dense hx δ hδ
    have j : h.wet r y ∈ Icc L M := by
      rw [h.wet_blue c hy]
      exact h.imprint_mem _ (Request.good_frame c hy) (Request.bound_frame c hy)
    exact ⟨(gap_mono_left j.1 _).trans (u _ (c.subset hy) _ hx i),
      (gap_anti_right j.2 _).trans (u _ hx _ (c.subset hy) ((c.symm ..).trans_le i))⟩
  exact ⟨gap_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε he => (b ε he).1.trans (zero_add ε).symm.le)
      (gap_nonneg ..)),
    gap_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε he => (b ε he).2.trans (zero_add ε).symm.le)
      (gap_nonneg ..))⟩

end Ready

end

namespace Ready

open CategoryTheory.Langlands

variable [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C]
  [LMS.CompletionTheory.{0}] [LengthComplete C]
  {d : Shelf p (BF C)} (h : d.Ready) {S : StudyOf p} {U : Region p}
  {r : Request p} (w : FB.Active (d.carrier r))

lemma point_uniform (c : r.f.Clean) {ε} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ r.f.valid, ∀ y ∈ r.f.valid,
      r.f.sep x y ≤ δ →
      dist (w.row.point (h.wet r x)) (w.row.point (h.wet r y)) < ε := by
  let f (t : ℝ) := (2 * r.fee) * (w.row.dim⁻¹ * t + w.row.dim⁻¹ * t)
  have ct : Continuous f := by unfold f; fun_prop
  have k : f 0 < ε ^ 2 := by unfold f; simpa using sq_pos_of_pos he
  obtain ⟨t, ht, ti⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0)).and
    (ct.continuousWithinAt.eventually (gt_mem_nhds k))).exists
  obtain ⟨δ, hδ, u⟩ := h.wet_uniform c ht
  refine ⟨δ, hδ, ?_⟩
  have m {x} (hx : x ∈ r.f.valid) :
      w.row.point (h.wet r x) ∈ Icc (shift 0 (-r.fee)) (shift 0 r.fee) := by
    rw [← w.row.point_base, ← w.row.point_shift, ← w.row.point_shift,
      mem_Icc, Row.point_le_point, Row.point_le_point]
    exact h.wet_mem c hx
  intro x hx y hy i
  refine lt_of_pow_lt_pow_left₀ 2 he.le ((BTMetric.control (m hx) (m hy)).trans_lt
    (lt_of_le_of_lt ?_ ti))
  rw [rdist, Row.gap_point, Row.gap_point]
  have nd := (inv_pos.mpr w.row.dim_pos).le
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (u _ hx _ hy i) nd)
      (mul_le_mul_of_nonneg_left (u _ hy _ hx ((c.symm ..).trans_le i)) nd))
    (mul_nonneg (by norm_num) (r.fee_nonneg c))

lemma wet_continuation (g : r.Good S U) :
    d.continuation r U w (fun z => w.row.point (h.wet r (r.f.obs z))) := by
  intro z hz ε he
  obtain ⟨δ, hδ, u⟩ := h.point_uniform w g.info.toClean he
  refine ⟨δ, hδ, fun y hy i => ?_⟩
  rw [← h.wet_blue g.info.toClean hy]
  exact u _ (g.info.subset hy) _ (g.info.valid hz) i.le

lemma wet_literal (g : r.Good S U) :
    (fun z => w.row.point (h.wet r (r.f.obs z))) ∈ d.literals S U w.row :=
  Literal.request _ g w (h.wet_continuation w g)

variable [Subsingleton (Eval C)]

def moving : Ground p → FB.system C w.row :=
  fun z => w.row.point (h.wet r (r.f.obs z))

omit [LengthComplete C] in
lemma plume_project {F : Fountain p X Y} (g : F.Good S U) (a : PosReal)
    (hx : FB.Active (d.obj a X)) (hy : FB.Active (d.obj a Y)) (n : ℝ) :
    let q : Request p := ⟨X, Y, F, a, n/a, -n/a⟩
    q.Good S U ∧ ∃ v : FB.Active (d.carrier q),
      ∃ e : v.row.Iso (fbSame hx.row hy.row).sum, ∀ z,
        plume (d.project a F (F.obs z) : Wire hx.row hy.row) n =
          (FB.system C).act e (h.moving v z) := by
  intro q
  have u : q.Good S U := by
    refine ⟨g, ?_⟩
    change 0 < X.rank + Y.rank
    rw [← h.win a X, ← h.win a Y]
    exact add_pos hx.pos hy.pos
  have v : FB.Active (d.carrier q) := active h _ u.rank_pos
  let B := (fbSame hx.row hy.row).sum
  obtain ⟨j, hj⟩ := h.axis_lifts q.a q.X q.Y
  let e : v.row.Iso B := ⟨j, fbSame ..⟩
  refine ⟨u, v, e, fun z => ?_⟩
  rw [moving, ← Row.point_act]
  change plume _ n = B.point (act ((bd C).iso j) (h.wet q (F.obs z)))
  rw [hj, h.axis_wet]
  have n1 : (q.a : ℝ) * q.r = n := mul_div_cancel₀ _ a.prop.ne'
  have n2 : (q.a : ℝ) * q.s = -n := mul_div_cancel₀ _ a.prop.ne'
  rw [level, level, n1, n2]
  rfl

include h in
lemma projects {F : Fountain p X Y} (g : F.Good S U) (a : PosReal)
    (hx : FB.Active (d.obj a X)) (hy : FB.Active (d.obj a Y)) :
    d.Projects S U a F hx hy (fun z => d.project a F (F.obs z)) where
  bound _ := d.project_bound ..
  blue _ hb := h.project_blue a g.toClean hb
  graph n := by
    obtain ⟨u, v, e, eq⟩ := h.plume_project g a hx hy n
    exact ⟨_, _, h.wet_literal v u, e, eq⟩

end Ready
end Shelf
end ArithmeticIntersections.Reel
end OAI.NumberTheory.Langlands
