module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Rays
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.BandGrid
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Elementary observations

Monotonicity, ranks and collisions. The shape and order may both be
enlarged, even at nonordinary places. Coverage by submasks and collision
at ordinary places.

For horizontal/floor shrinkage and slab interpolation see `Restr.Diagram.Valid.RayShrink`.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Finset Restr Incidence
open scoped Ac

variable {V A G ι : Type}
variable {W : World V A G} {x : A → ℝ} {a : V → ℝ}
variable {v : V} {w u : ℝ} {J K : Band G}

namespace Incidence

theorem shorter (h : W.Short K) (h' : J ≤ K) : W.Short J :=
  (Band.span_mono h').trans h

theorem push_sup_finset {C : Ac} [Abel C] {X Y : C} (f : Mor X Y)
    {α : Type*} (s : Finset α) (x : α → Sb X) :
    f.push (s.sup x) = s.sup fun i => f.push (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [sup_insert, sup_insert, Mor.push_sup, ih]

theorem ray_le_row {C : Ac} [Abel C] [Fintype V] {D : Diagram C V A G}
    (v) (t : V → ℝ) :
    ray D W x a w J v (t v) ≤ row D W x a w J t :=
  le_sup (f := fun v => ray D W x a w J v (t v)) (mem_univ v)

end Incidence

namespace Restr.Diagram.Valid

variable [Fintype V] [Fintype A] {C : Ac} [Abel C] [Measured C]
  {D : Diagram C V A G} (h : D.Valid W)
include h

section rays
variable {s t : ℝ}

theorem through_send {r r' : ℝ} (hx : 0 ≤ width x)
    (hrr' : r' ≤ r) (hr : W.hub v x ≤ r')
    (hw : 0 ≤ w) (hwu : w ≤ u) (hJK : J ≤ K) (hK : W.Short K) (l t : ℝ) :
    ((D.loc v).send r w J r' u K).seg l t ≫ₐ D.test v x a r' u K l t =
      D.test v x a r w J l t := by
  rw [test, ← Mor.seq_assoc, ← Mor.seg_seq,
    (h.basic v).send_emit hx hrr' hr hw hwu hJK hK]
  rfl

private theorem through_depth (hx : 0 ≤ width x) (hst : s ≤ t) {r : ℝ} :
    ((D.loc v).jet r w J).ch (a v) s (a v) t ≫ₐ D.test v x a r w J (a v) t =
      D.test v x a r w J (a v) s := by
  rw [test, ← Mor.seq_assoc, Mor.seg_nat _ le_rfl hst, Mor.seq_assoc,
    h.ch_read v hx le_rfl hst le_rfl]
  rfl

theorem ray_depth (hx : 0 ≤ width x) (hst : s ≤ t) :
    ray D W x a w J v s ≤ ray D W x a w J v t := by
  rw [ray, ← h.through_depth hx (add_le_add le_rfl hst)]
  exact Mor.range_seq_le ..

theorem ray_mono (hx : 0 ≤ width x) (hw : 0 ≤ w) (hwu : w ≤ u)
    (hJK : J ≤ K) (hK : W.Short K) (hst : s ≤ t) :
    ray D W x a w J v s ≤ ray D W x a u K v t := by
  apply (h.ray_depth hx hst).trans
  rw [ray, ← h.through_send hx le_rfl le_rfl hw hwu hJK hK]
  exact Mor.range_seq_le ..

theorem ray_bot (hx : 0 ≤ width x) (ht : t ≤ 0) :
    ray D W x a w J v t = ⊥ := by
  rw [ray, test]
  have hz := ((h.basic v).slab hx).zero (by simpa : a v + t ≤ a v)
  rw [← Mor.aid_seq (D.read ..), hz]
  simp

theorem ray_rank (hw : 0 ≤ w) (hJ : W.Short J) (ht : 0 ≤ t) :
    rk (ray D W x a w J v t) ≤ mass w J * (W.n v * t) := by
  apply ((len C).rk_le_src _).trans
  rw [((h.basic v).jet _ hw hJ).len (by simpa)]
  exact le_of_eq (by ring)

omit h [Fintype V] [Fintype A] in
private lemma gap_range {X Y Z : C} {f : Mor X Y} (hf : f.Monic) (g : Mor Y Z) :
    gap g.range (f ≫ₐ g).range ≤ len C Y - len C X := by
  rw [Mor.range_seq, ← g.push_top]
  apply (g.gap_push ..).trans
  rw [gap, top_inf_eq, Sb.rk_top]
  exact sub_le_sub le_rfl ((len C).rk_monic hf).ge

theorem ray_gap (hx : 0 ≤ width x) (hw : 0 ≤ w) (hwu : w ≤ u)
    (hJK : J ≤ K) (hK : W.Short K) (hs : 0 ≤ s) (hst : s ≤ t) :
    gap (ray D W x a u K v t) (ray D W x a w J v s) ≤
      mass u K * (W.n v * t) - mass w J * (W.n v * s) := by
  have hJ := shorter hK hJK
  have hst' : a v + s ≤ a v + t := add_le_add le_rfl hst
  rw [ray, ray, ← h.through_send hx le_rfl le_rfl hw hwu hJK hK,
    ← h.through_depth hx hst', ← Mor.seq_assoc]
  have hu := hw.trans hwu
  apply (gap_range ((h.basic v).send_mono _ hw hwu hJK hK _ _ |>.seq
    (((h.basic v).jet _ hu hK).toExact.monic _ hst')) _).trans
  rw [((h.basic v).jet _ hu hK).len (by simpa using hs.trans hst),
    ((h.basic v).jet _ hw hJ).len (by simpa)]
  exact le_of_eq (by ring)

theorem ray_cover (hv : v ∈ W.ordinary) (hx : 0 ≤ width x)
    (hw : 0 ≤ w) (hJ : W.Short J) [Fintype ι] (K : ι → Band G)
    (hc : univ.sup K = J) (t : ℝ) :
    (univ.sup fun i => ray D W x a w (K i) v t) = ray D W x a w J v t := by
  have hle (i) : K i ≤ J := hc ▸ le_sup (mem_univ i)
  symm
  rw [ray, ← Mor.push_top, ← (h.ordinary hv).cover _ hw hJ K hc,
    push_sup_finset]
  refine sup_congr rfl fun i _ => ?_
  rw [← Mor.range_seq, h.through_send hx le_rfl le_rfl hw le_rfl (hle i) hJ, ray]

/-- Covered by masks, perhaps extending beyond this mask. -/
theorem ray_cover_le (hv : v ∈ W.ordinary) (hx : 0 ≤ width x)
    (hw : 0 ≤ w) (hJ : W.Short J)
    {K : ι → Band G} {s : Finset ι} (hc : J ≤ s.sup K) {t : ℝ}
    (hK : ∀ i ∈ s, W.Short (K i)) {Y : Sb (D.box x a)}
    (hy : ∀ i ∈ s, ray D W x a w (K i) v t ≤ Y) :
    ray D W x a w J v t ≤ Y := by
  let I (i : s) := J ⊓ K i
  have he : univ.sup I = J := by
    refine le_antisymm (Finset.sup_le fun i _ => inf_le_left) ?_
    intro p hp
    obtain ⟨i, hi, hm⟩ := Band.mem_finset_sup.mp (hc hp)
    exact Band.mem_finset_sup.mpr ⟨⟨i, hi⟩, mem_univ _, hp, hm⟩
  rw [← h.ray_cover hv hx hw hJ I he t]
  exact Finset.sup_le fun i _ =>
    (h.ray_mono hx hw le_rfl inf_le_right (hK _ i.property) le_rfl).trans (hy _ i.property)

theorem ray_forward (hv : v ∈ W.ordinary) (hx : 0 ≤ width x)
    (hw : 0 ≤ w) (hwu : w ≤ u) (hJ : W.Short J) (hK : W.Short K)
    (hp : W.Pair v J K) (ht : t ≤ (u - w) * (Real.exp K.left * W.L v)) :
    ray D W x a w J v t ≤ ray D W x a u K v t := by
  obtain ⟨_, -, he⟩ := (h.ordinary hv).forward (W.hub v x) hw hwu hJ hK hp
    (l := a v) (t := a v + t) (by simpa)
  rw [ray, test, ← he hx le_rfl, Mor.seq_assoc]
  exact Mor.range_seq_le ..

theorem ray_reverse (hv : v ∈ W.ordinary) (hx : 0 ≤ width x)
    {u' : ℝ} (hu' : 0 ≤ u') (hu : u' ≤ u) (hw : u - u' ≤ w)
    (hJ : W.Short J) (hK : W.Short K)
    (hp : W.Pair v J K) (hst : s ≤ t)
    (hs : s ≤ (w - (u - u')) * (Real.exp K.left * W.L v))
    (ht : (w + u') * (Real.exp K.right * W.L v) ≤ t) :
    ray D W x a u K v s ≤ ray D W x a w J v t ⊔ ray D W x a u' K v t := by
  have hst' : a v + s ≤ a v + t := add_le_add le_rfl hst
  simp only [ray, test]
  rw [← h.ch_read v hx le_rfl hst' le_rfl]
  rw [← Mor.seq_assoc, Mor.range_seq]
  apply ((D.read ..).push_mono ((h.ordinary hv).reverse hx le_rfl hu' hu hw hJ hK hp hst'
    (by simpa) (by simpa))).trans
  rw [Mor.push_sup, ← Mor.range_seq, ← Mor.range_seq]

end rays

section rows

variable {s t : V → ℝ}

theorem row_depth (hx : 0 ≤ width x) (hst : s ≤ t) :
    row D W x a w J s ≤ row D W x a w J t :=
  sup_mono_fun fun v _ => h.ray_depth hx (hst v)

theorem row_mono (hx : 0 ≤ width x) (hw : 0 ≤ w) (hwu : w ≤ u)
    (hJK : J ≤ K) (hK : W.Short K) (hst : s ≤ t) :
    row D W x a w J s ≤ row D W x a u K t :=
  sup_mono_fun fun v _ => h.ray_mono hx hw hwu hJK hK (hst v)

theorem row_le (hx : 0 ≤ width x) {Y : Sb (D.box x a)}
    (hy : ∀ v, 0 < t v → ray D W x a w J v (t v) ≤ Y) :
    row D W x a w J t ≤ Y := by
  refine Finset.sup_le fun v _ => ?_
  rcases lt_or_ge 0 (t v) with hp | hp
  · exact hy v hp
  · rw [h.ray_bot hx hp]
    exact bot_le

theorem row_zero (hx : 0 ≤ width x) : row D W x a w J 0 = ⊥ :=
  le_bot_iff.mp (h.row_le hx (fun _ hp => (lt_irrefl _ hp).elim))

theorem row_sup (hx : 0 ≤ width x) (s t : V → ℝ) :
    row D W x a w J (s ⊔ t) = row D W x a w J s ⊔ row D W x a w J t := by
  apply le_antisymm _
    (_root_.sup_le (h.row_depth hx le_sup_left) (h.row_depth hx le_sup_right))
  refine Finset.sup_le fun v _ => ?_
  rcases le_total (s v) (t v) with hv | hv
  · rw [Pi.sup_apply, sup_eq_right.mpr hv]
    exact (ray_le_row v t).trans le_sup_right
  · rw [Pi.sup_apply, sup_eq_left.mpr hv]
    exact (ray_le_row v s).trans le_sup_left

theorem row_rank (hw : 0 ≤ w) (hJ : W.Short J) (ht : 0 ≤ t) :
    rk (row D W x a w J t) ≤ mass w J * W.dot t := by
  rw [World.dot, mul_sum]
  exact ((isRank_rk (Sb.rk_bot _)).finset_sup_le ..).trans <|
    sum_le_sum fun v _ => h.ray_rank hw hJ (ht v)

theorem row_gap (hx : 0 ≤ width x) (hw : 0 ≤ w) (hwu : w ≤ u)
    (hJK : J ≤ K) (hK : W.Short K) (hs : 0 ≤ s) (hst : s ≤ t) :
    gap (row D W x a u K t) (row D W x a w J s) ≤
      mass u K * W.dot t - mass w J * W.dot s := by
  rw [World.dot, World.dot, mul_sum, mul_sum, ← sum_sub_distrib]
  exact (gap_finset_sup_sup_le ..).trans <|
    sum_le_sum fun v _ => h.ray_gap hx hw hwu hJK hK (hs v) (hst v)

theorem row_translate (hx : 0 ≤ width x)
    {b : V → ℝ} (hab : W.degree a = W.degree b)
    (s : Finset ι) (w : ι → ℝ) (J : ι → Band G) (t : ι → V → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hJ : ∀ i ∈ s, W.Short (J i)) :
    rk (s.sup fun i => row D W x a (w i) (J i) (t i)) =
      rk (s.sup fun i => row D W x b (w i) (J i) (t i)) := by
  let f c (p : s × V) := ray D W x c (w p.1) (J p.1) p.2 (t p.1 p.2)
  have he c : (s.sup fun i => row D W x c (w i) (J i) (t i)) = univ.sup (f c) :=
    le_antisymm
      (Finset.sup_le fun i hi => Finset.sup_le fun v _ =>
        le_sup (f := f c) (mem_univ (⟨i, hi⟩, v)))
      (Finset.sup_le fun p _ => le_sup_of_le p.1.property (ray_le_row _ _))
  rw [he, he]
  exact h.translate hx hab (fun p : s × V => p.2) (fun p => W.hub p.2 x)
    (fun p => w p.1) (fun p => J p.1) (fun p => t p.1 p.2)
    (fun _ => le_rfl) (fun p => hw _ p.1.property) (fun p => hJ _ p.1.property)

end rows
end Restr.Diagram.Valid

/-- RR, phrased for a row. -/
theorem Restr.Diagram.Bounded.row_rank
    [Fintype V] [Fintype A] {C : Ac} [Abel C] [Measured C]
    {D : Diagram C V A G} {B : Budget G} (h : D.Bounded W B)
    (hx : 0 ≤ width x) (ha : 0 ≤ W.degree a)
    {t} (ht : 0 ≤ t) (hw : 0 < w) (hJ : W.Short J)
    {e} (he : B (width x) (W.degree a) (W.dot t) w J e) :
    rk (row D W x a w J t) ≤
      width x * cost w J + W.degree a * mass w J + e :=
  h hx ha ht hw hJ he

end OAI.NumberTheory.Langlands.WeightMonodromy
