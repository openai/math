module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Site
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Page

/-! Collector and payment API used for focused reading. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

abbrev stock := d.base d.w
abbrev dual (n) := (d.T n).passive d.stock
abbrev duet (n) := (d.base n).tensor d.stock
abbrev width (n) := (d.T n).width

theorem duet_neutral (n) : (d.duet n).Neutral := (d.neutral n).tensor (d.neutral _)

theorem width_pos (n) : 0 < d.width n := (d.valid n).width_pos
theorem rank_width (n) : (d.base n).rank = d.width n :=
  (d.rank n).trans (d.size n).symm
theorem duet_rank (n) : (d.duet n).rank = d.width n * d.stock.rank := by
  rw [duet, rank_tensor, d.rank_width]

theorem wide : Tendsto d.width atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  rw [width, d.size]
  linarith

variable (A B : d.R.Bundle)

theorem tensor_inf (X X' : A.Cut) (Y Y' : B.Cut) :
    (X ⊓ X').tensor (Y ⊓ Y') = X.tensor Y ⊓ X'.tensor Y' := by
  rw [d.tensor_rect, d.tensor_rect, d.tensor_rect, InfHomClass.map_inf, InfHomClass.map_inf]
  ac_rfl

theorem gap_tensor_left (X X' : A.Cut) (Y : B.Cut) :
    gap (X.tensor Y) (X'.tensor Y) = gap X X' * rk Y := by
  rw [gap, gap, ← d.tensor_inf, inf_idem, Sb.rk_tensor, Sb.rk_tensor, sub_mul]

abbrev anchor (n) (K) (i) := d.cell n (d.q.high i) K

theorem anchor_fit (n) : ∀ᶠ i in d.q.flt, (d.q.high i).mass < d.width n :=
  d.probe.mass.eventually (gt_mem_nhds (d.width_pos n))

variable {d} in
abbrev Page.site (J : d.Page) (t : Row) : d.Site := ⟨t.2, J.depth t⟩

abbrev site (B) := (d.deep B).site

theorem samples_reads {n} {B : Box d.L} (fit : B.mass < d.width n) :
    ∀ᶠ t in d.samples B, (d.site B t).Reads n (-1) (d.q.high t.1) B := by
  filter_upwards [d.samples_lens B, d.samples_mem B,
    (d.samples_tendsto B).eventually (d.anchor_fit n)] with t g m f
  exact ⟨g,m,f,fit⟩

abbrev piece (F : Set d.M) (r : ℝ) : d.stock.Cut := d.cell d.w (d.g.D.shift r) F

def shard (n : ℕ) (B : Box d.L) (K F : Set d.M) (r : ℝ) : (d.duet n).Cut :=
  (d.cell n B K).tensor (d.piece F r)

structure Collects (n) (m : d.M) (F : Set d.M) (η : ℝ) (c : (d.duet n).Cut) : Prop where
  wide : d.w ≤ n
  clear : (d.duet n).Clear c
  cap : ∃ N ∈ 𝓝 m, ∀ K, MeasurableSet K → K ⊆ N →
    ∀ᶠ i in d.q.flt, gap (d.shard n (d.q.high i) K F i.2) c ≤ η * rk (d.anchor n K i)

theorem mass_pos {m : d.M} {N} (h : N ∈ 𝓝 m) : 0 < d.σ.real N := by
  have x : m ∈ d.σ.support := d.v.support.symm ▸ mem_univ _
  exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp x N h).ne' (measure_ne_top _ _)

class Visible : Prop where
  collect (m : d.M) {F G} : IsCompact F → IsCompact G → Disjoint F G → ∀ {η}, 0 < η →
    ∀ᶠ n in atTop, ∃ c c', d.Collects n m F η c ∧ d.Collects n m G η c' ∧
      rk (c ⊓ c') ≤ η * d.width n
  payment (n) (A : d.R.Bundle) (ha : A.Neutral) (pa : 0 < A.rank)
    {B : Box d.L} (fit : B.mass < d.width n)
    {x} (hx : x ≤ up (d.base n) A ((d.T n).slot B)) {K} (hK : MeasurableSet K) :
    ∃ r, (d.thin B).Mass (fun t =>
      rk ((d.site B t).sp _ (up _ _ (d.anchor n K t.1)) ⊓
        (d.site B t).sp _ x)) r ∧ r ≤ d.σ.real K * rk x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
