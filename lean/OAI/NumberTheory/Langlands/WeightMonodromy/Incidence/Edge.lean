module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Masks
public import OAI.NumberTheory.Langlands.WeightMonodromy.RayBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.DiagramAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route.Open
import OAI.NumberTheory.Langlands.BandGrid

/-!
# Edge observations

Depths, collisions and the two vertex containments. Also a quantitative
statement about shortening the edge to fit an age prefix (for the
enhanced `GrowingSquare` conclusion).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Finset Real

variable {V A G L ι κ : Type}
  {W : World V A G} {lab : G → L} {P : Route V L}
  {Q : Meshed L ι} {U : Meshed L κ} {z : Q.Vert} {h : U.Vert} {v : V}

/-- The predecessor mask. -/
def predMask (W : World V A G) (lab : G → L) (U : Meshed L κ) (h : U.Vert) (v : V) :
    Band G :=
  (mask lab U h).shift (W.L v) (W.frob v).symm

lemma predPair : W.Pair v (predMask W lab U h v) (mask lab U h) :=
  ⟨1, by decide, by ext; simp [predMask]⟩

lemma short_shift {J : Band G} (h : W.Short J) (a : ℝ) (e : Equiv.Perm G) :
    W.Short (J.shift a e) := by
  refine le_trans ?_ h
  by_cases he : J.shift a e = ⊥
  · simpa only [he, Band.span_bot] using J.span_nonneg
  · have hsub : J.shift a e ≤ Band.Ico (J.left + a) (J.right + a) := by
      rintro ⟨s, g⟩ hsg
      have hm := J.le_hull (Band.mem_shift.mp hsg)
      exact ⟨le_sub_iff_add_le.mp hm.1, sub_lt_iff_lt_add.mp hm.2⟩
    simpa [Band.span] using sub_le_sub (Band.right_le he hsub) (Band.le_left he hsub)

namespace Routed

lemma mem_predMask (r : Routed W lab P) (hv : v ∈ P.active) {s : ℝ} {g : G} :
    (s, g) ∈ predMask W lab U h v ↔
      s ∈ (U.seg h).shift (P.logP v) ∧ lab g = (P.frob v).symm (U.label h) := by
  rw [predMask, Band.mem_shift, Equiv.symm_symm, mem_mask, r.frob _ hv, Seg.mem_shift,
    r.logs _ hv, Equiv.eq_symm_apply]

lemma le_predMask (r : Routed W lab P) (b : P.Link Q U z h v) :
    mask lab Q z ≤ predMask W lab U h v := by
  rintro ⟨s, g⟩ ⟨hs, hg⟩
  rw [r.mem_predMask b.active]
  exact ⟨Seg.mem_mono b.inside hs, hg.trans b.symm_label.symm⟩

lemma predMask_cover (r : Routed W lab P) (b : P.Pred Q.toSide U h v)
    (hq : Q.Good) (cut : P.LowCut Q U)
    {s : Finset Q.Vert} (hs : ∀ z, P.Link Q U z h v → z ∈ s) :
    predMask W lab U h v ≤ s.sup (mask lab Q) := by
  rintro ⟨t, g⟩ hp
  obtain ⟨ht, hg⟩ := (r.mem_predMask b.active).mp hp
  obtain ⟨z, c, hz⟩ := b.cover hq cut ht
  exact Band.mem_finset_sup.mpr ⟨z, hs z c, hz, hg.trans c.symm_label⟩

end Routed

namespace Route

open Classical in
/-- Edge depth schedule. -/
def plan (P : Route V L) (Q : Meshed L ι) (U : Meshed L κ)
    (z : Q.Vert) (h : U.Vert) (v : V) : ℝ :=
  if P.Link Q U z h v then P.depth Q U.toSide z v else 0

lemma Link.plan (b : P.Link Q U z h v) : P.plan Q U z h v = P.depth Q U.toSide z v :=
  ite_eq_left b

lemma link_of_plan (hp : P.plan Q U z h v ≠ 0) : P.Link Q U z h v :=
  by_contradiction fun hn => hp (ite_eq_right hn)

namespace Open

variable [Finite L] (c : P.Open Q U)
include c

lemma plan_nonneg (z : Q.Vert) (h : U.Vert) : 0 ≤ P.plan Q U z h := by
  intro v
  unfold plan
  split
  · exact (c.depth_pos _ ‹P.Link Q U z h v›.active).le
  · exact le_rfl

lemma depth_le {t} (hc : P.Covers Q.toSide U.toSide t) (z : Q.Vert) (hv : v ∈ P.active) :
    P.depth Q U.toSide z v ≤ t v := by
  have hr : (Q.seg z).rep ≤ Q.I.hi :=
    (c.low.seg_pos z).rep_mem.2.le.trans (c.low.seg_le z).2
  have hu := c.high.highOrd_pos c.H_pos
  have hl := c.logP_pos v hv
  apply le_trans _ (hc _ hv)
  rw [depth]
  calc
    _ ≤ 1 * U.highOrd P.H * P.logP v * exp (Q.I.hi - P.logP v) := by
      gcongr
      exact c.factor_le
    _ = _ := by rw [sub_eq_add_neg, exp_add]; ring

lemma plan_le {t} (ht : 0 ≤ t) (hc : P.Covers Q.toSide U.toSide t)
    (z : Q.Vert) (h : U.Vert) : P.plan Q U z h ≤ t := by
  intro v
  unfold plan
  split
  · exact c.depth_le hc z ‹P.Link Q U z h v›.active
  · exact ht v

lemma orders : Q.lowOrd P.d < U.highOrd P.H := by
  have hx := pos_of_mul_pos_right c.factor (exp_pos _).le
  exact (div_lt_one (c.high.highOrd_pos c.H_pos)).mp (sub_pos.mp hx)

lemma collision_depth (fine : U.Fine P.η) (b : P.Link Q U z h v) :
    P.depth Q U.toSide z v ≤
      (U.highOrd P.H - Q.lowOrd P.d) * (exp (U.seg h).lo * P.logP v) := by
  have hr := (b.sub_mem (c.low.seg_pos z).rep_mem).2
  have hl := c.logP_pos v b.active
  have ho := sub_pos.mpr c.orders
  have hsp := fine.seg_span h
  rw [depth, Route.factor, mul_assoc (exp _), sub_mul (1:ℝ), one_mul,
    div_mul_cancel₀ _ (c.high.highOrd_pos c.H_pos).ne']
  calc
    _ = (U.highOrd P.H - Q.lowOrd P.d) *
        (exp (-P.η + ((Q.seg z).rep - P.logP v)) * P.logP v) := by rw [exp_add]; ring
    _ ≤ _ := by gcongr; unfold Seg.span at hsp; linarith only [hr, hsp]

end Open
end Route

variable [Fintype V] {C : Ac} [Abel C]
  {D : Diagram C V A G} {x : A → ℝ} {a t : V → ℝ}

/-- Edge with a schedule scaling factor (`1` gives the full edge). -/
def cutEdge (D : Diagram C V A G) (W : World V A G)
    (x : A → ℝ) (a : V → ℝ) (lab : G → L) (P : Route V L)
    (Q : Meshed L ι) (U : Meshed L κ)
    (r : ℝ) (z : Q.Vert) (h : U.Vert) : Sb (D.box x a) :=
  row D W x a (Q.lowOrd P.d) (mask lab Q z) (r • P.plan Q U z h)

lemma cutEdge_one :
    cutEdge D W x a lab P Q U 1 z h = edge D W x a lab P Q U z h := by
  rw [cutEdge, one_smul]
  rfl

variable [Fintype A] [Measured C]

structure Contact (D : Diagram C V A G) (W : World V A G)
    (x : A → ℝ) (lab : G → L) (P : Route V L)
    (Q : Meshed L ι) (U : Meshed L κ) : Prop
    extends P.Open Q U, Routed W lab P where
  diagram : D.Valid W
  horiz : 0 ≤ width x
  span : P.η ≤ W.span
  fine_low : Q.Fine P.η
  fine_high : U.Fine P.η

namespace Contact

variable (c : Contact D W x lab P Q U)
include c

lemma low_short (z : Q.Vert) : W.Short (mask lab Q z) := by
  rw [World.Short, c.span_mask c.low z]
  exact (c.fine_low.seg_span z).trans c.span

lemma high_short (h : U.Vert) : W.Short (mask lab U h) := by
  rw [World.Short, c.span_mask c.high h]
  exact (c.fine_high.seg_span h).trans c.span

lemma pred_short (h : U.Vert) (v) : W.Short (predMask W lab U h v) :=
  short_shift (c.high_short h) _ _

variable [Finite L] {r : ℝ}

lemma ord_pos : 0 < Q.lowOrd P.d := c.low.lowOrd_pos c.d_pos

lemma weight (z : Q.Vert) (h : U.Vert) :
    P.weight Q U z h = Q.breadth (Q.lowOrd P.d) z * W.dot (P.plan Q U z h) := by
  rw [World.dot, mul_sum, Route.weight, ← c.weights]
  refine sum_congr rfl fun v _ => ?_
  by_cases b : P.Link Q U z h v
  · rw [b.plan, b.portion_depth c.low]
  · rw [Route.portion_zero b, Route.plan, ite_eq_right b, mul_zero, mul_zero]

lemma edge_rank [Finite G] (z : Q.Vert) (h : U.Vert) :
    rk (edge D W x a lab P Q U z h) ≤ P.weight Q U z h := by
  rw [c.weight, ← c.mass_mask c.low]
  exact c.diagram.row_rank c.ord_pos.le (c.low_short z) (c.plan_nonneg z h)

lemma edge_left (hc : P.Covers Q.toSide U.toSide t) (ht : 0 ≤ t)
    (z : Q.Vert) (h : U.Vert) :
    edge D W x a lab P Q U z h ≤ vertex D W x a lab (Q.lowOrd P.d) Q t z :=
  c.diagram.row_depth c.horiz (c.plan_le ht hc z h)

lemma cut_le (hr : r ≤ 1) (z : Q.Vert) (h : U.Vert) :
    cutEdge D W x a lab P Q U r z h ≤ edge D W x a lab P Q U z h :=
  c.diagram.row_depth c.horiz
    (fun v => mul_le_of_le_one_left (c.plan_nonneg z h v) hr)

lemma cut_gap [Finite G] (hr : 0 ≤ r) (hr' : r ≤ 1) (z : Q.Vert) (h : U.Vert) :
    gap (edge D W x a lab P Q U z h) (cutEdge D W x a lab P Q U r z h) ≤
      (1 - r) * P.weight Q U z h := by
  let t := P.plan Q U z h
  have h0 : 0 ≤ r • t := fun v => mul_nonneg hr (c.plan_nonneg z h v)
  have h1 : r • t ≤ t := fun v => mul_le_of_le_one_left (c.plan_nonneg z h v) hr'
  have he : W.dot (r • t) = r * W.dot t := by
    rw [World.dot, World.dot, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ r _
  apply (c.diagram.row_gap c.horiz c.ord_pos.le le_rfl le_rfl (c.low_short z) h0 h1).trans
  rw [c.weight, c.mass_mask c.low, he]
  dsimp only [t]
  exact le_of_eq (by ring)

lemma cut_right (hc : P.Covers Q.toSide U.toSide t) {u : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hu : 0 < r → r * (U.highOrd P.H - Q.lowOrd P.d) ≤ u - Q.lowOrd P.d)
    (z : Q.Vert) (h : U.Vert) :
    cutEdge D W x a lab P Q U r z h ≤ vertex D W x a lab u U t h := by
  refine c.diagram.row_le c.horiz fun v hv => ?_
  change 0 < r * P.plan Q U z h v at hv
  replace hu := hu (pos_of_mul_pos_left hv (c.plan_nonneg _ _ _))
  have hwu : Q.lowOrd P.d ≤ u := sub_nonneg.mp
    ((mul_nonneg hr (sub_nonneg.mpr c.orders.le)).trans hu)
  have b := Route.link_of_plan (pos_of_mul_pos_right hv hr).ne'
  apply (c.diagram.ray_mono c.horiz c.ord_pos.le le_rfl (c.le_predMask b)
    (c.pred_short ..) le_rfl).trans
  have bound : r * P.plan Q U z h v ≤
      (u - Q.lowOrd P.d) * (exp (mask lab U h).left * W.L v) := by
    rw [b.plan, c.left_mask c.high, ← c.logs _ b.active]
    apply (mul_le_mul_of_nonneg_left (c.collision_depth c.fine_high b) hr).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu
      (mul_nonneg (exp_pos _).le (c.logP_pos _ b.active).le)
  apply (c.diagram.ray_forward (c.ordinary b.active) c.horiz c.ord_pos.le hwu
    (c.pred_short ..) (c.high_short _) predPair bound).trans
  apply le_trans _ (ray_le_row v t)
  apply c.diagram.ray_depth c.horiz
  apply (mul_le_of_le_one_left (c.plan_nonneg _ _ _) hr').trans
  rw [b.plan]
  exact c.depth_le hc z b.active

lemma edge_right (hc : P.Covers Q.toSide U.toSide t)
    (z : Q.Vert) (h : U.Vert) :
    edge D W x a lab P Q U z h ≤ vertex D W x a lab (U.highOrd P.H) U t h := by
  rw [← cutEdge_one]
  exact c.cut_right hc zero_le_one le_rfl (by simp) z h

/-- If all edges on a predecessor at one place are known, recover
the entire mask there through any common depth. -/
lemma pred_le [Fintype ι] (cut : P.LowCut Q U) (b : P.Pred Q.toSide U h v)
    {d : ℝ} (hd : ∀ z, P.Link Q U z h v → d ≤ P.depth Q U.toSide z v)
    {Y : Sb (D.box x a)}
    (hy : ∀ z, P.Link Q U z h v → edge D W x a lab P Q U z h ≤ Y) :
    ray D W x a (Q.lowOrd P.d) (predMask W lab U h v) v d ≤ Y := by
  classical
  have hm : predMask W lab U h v ≤ ({z | P.Link Q U z h v} : Finset _).sup (mask lab Q) :=
    c.predMask_cover b c.low cut fun z hz => by simpa
  refine c.diagram.ray_cover_le (c.ordinary b.active) c.horiz c.ord_pos.le
    (c.pred_short ..) hm (fun z _ => c.low_short z) ?_
  intro z hz
  have l := (mem_filter.mp hz).2
  apply le_trans _ ((ray_le_row v (P.plan Q U z h)).trans (hy z l))
  exact c.diagram.ray_depth c.horiz ((hd z l).trans_eq l.plan.symm)

end Contact
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
