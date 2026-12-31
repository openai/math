module

public import OAI.NumberTheory.Langlands.LMS.Sections
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Good sections are closed under interpolation

There is no hypothesis here that *all* bounded points be good, nor
that endpoints be bounded. We use the two extremal descriptions of
the interpolant, as a supremum and an infimum of lattice-polynomial
values. Taking finite joins/meets gives lower/upper envelopes getting
arbitrarily close. This approximation can be made uniform by
compactness of sample space.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory

open _root_.Filter Topology

namespace Sections

section

variable {I X : Type*} [Preorder I] [Lattice X] [Ranked X]

private lemma squeeze_rank [RankCC X]
    {l u : I → X} {z : X} (ml : Monotone l) (mu : Antitone u)
    (hl : IsLUB (Set.range l) z) (hu : IsGLB (Set.range u) z) :
    Tendsto (fun i => rdist (l i) (u i)) atTop (𝓝 0) := by
  let := Ranked.metricSpace X
  let : RankMetric X := ⟨fun _ _ => rfl⟩
  let := RankMetric.supConvergenceClass X
  let := RankMetric.infConvergenceClass X
  simpa only [dist_self] using! (tendsto_atTop_isLUB ml hl).dist (tendsto_atTop_isGLB mu hu)

private lemma squeeze [Nonempty I] [BT X] [MetricSpace X] [BTMetric X] [CompleteSpace X]
    {l u : I → X} {z : X} (ml : Monotone l) (mu : Antitone u)
    (hl : IsLUB (Set.range l) z) (hu : IsGLB (Set.range u) z) :
    Tendsto (fun i => dist (l i) (u i)) atTop (𝓝 0) := by
  let := BTMetric.rankCC X
  let k := Classical.arbitrary I
  have le (i j : I) : l i ≤ u j :=
    (hl.1 (Set.mem_range_self i)).trans (hu.1 (Set.mem_range_self j))
  exact (BTMetric.tendsto_dist_iff_of_mem_Icc
    ((eventually_ge_atTop k).mono fun i hi => ⟨ml hi, le i k⟩)
    ((eventually_ge_atTop k).mono fun i hi => ⟨le k i, mu hi⟩)).mpr
      (squeeze_rank ml mu hl hu)

end

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [TopologicalSpace Ω]
  [MeasurableSpace Ω] [CompactSpace Ω]
  {S : LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  (s : Sections S μ L) {A : Row C} {x y : S A}

/-- A section squeezed between good sections with envelopes meeting
pointwise is good with representative given by that meeting point. -/
theorem sandwich {T : Type*} [Nonempty T]
    {l u : T → S A} {z : S A} {f : (i : Ω) → L i A}
    (gl : ∀ t, s.Good (l t)) (gu : ∀ t, s.Good (u t))
    (ll : ∀ t, l t ≤ z) (uu : ∀ t, z ≤ u t)
    (hl : ∀ i, IsLUB (Set.range fun t => s.rep (l t) i) (f i))
    (hu : ∀ i, IsGLB (Set.range fun t => s.rep (u t) i) (f i)) :
    s.Good z ∧ ∀ i, s.rep z i = f i := by
  -- Every good minorant is below f since it's below every upper bound term.
  have low {x} (gx : s.Good x) (hx : x ≤ z) (i) : s.rep x i ≤ f i :=
    (hu i).2 (Set.forall_mem_range.mpr fun t => gx.le (gu t) (hx.trans (uu t)) i)
  have high {x} (gx : s.Good x) (hx : z ≤ x) (i) : f i ≤ s.rep x i :=
    (hl i).2 (Set.forall_mem_range.mpr fun t => (gl t).le gx ((ll t).trans hx) i)
  suffices g : s.Good z from
    ⟨g, fun i => le_antisymm (low g le_rfl i) (high g le_rfl i)⟩
  -- Directed system of all good bounds
  let D := {x // s.Good x ∧ x ≤ z} × OrderDual {x // s.Good x ∧ z ≤ x}
  let pair (t) : D := (⟨_,gl t,ll t⟩,⟨_,gu t,uu t⟩)
  have : Nonempty D := ⟨pair (Classical.arbitrary T)⟩
  have : IsDirectedOrder D := by
    refine ⟨?_⟩
    rintro ⟨⟨x,gx,hx⟩,⟨y,gy,hy⟩⟩ ⟨⟨x',gx',hx'⟩,⟨y',gy',hy'⟩⟩
    refine ⟨(⟨_,gx.sup gx', sup_le hx hx'⟩,⟨_,gy.inf gy', le_inf hy hy'⟩), ?_, ?_⟩
    · exact ⟨show x ≤ x ⊔ x' from le_sup_left, show y ⊓ y' ≤ y from inf_le_left⟩
    · exact ⟨show x' ≤ x ⊔ x' from le_sup_right, show y ⊓ y' ≤ y' from inf_le_right⟩
  let m (i) (k : D) := s.rep k.1.1 i
  let n (i) (k : D) := s.rep k.2.1 i
  have hm (i) : IsLUB (Set.range (m i)) (f i) := by
    refine ⟨Set.forall_mem_range.mpr (fun k => low k.1.2.1 k.1.2.2 i), fun x hx => ?_⟩
    exact (hl i).2 (Set.forall_mem_range.mpr fun t => hx (Set.mem_range_self (pair t)))
  have hn (i) : IsGLB (Set.range (n i)) (f i) := by
    refine ⟨Set.forall_mem_range.mpr (fun k => high k.2.2.1 k.2.2.2 i), fun x hx => ?_⟩
    exact (hu i).2 (Set.forall_mem_range.mpr fun t => hx (Set.mem_range_self (pair t)))
  have ml (i) : Monotone (m i) := fun a b h =>
    Good.le a.1.2.1 b.1.2.1 h.1 i
  have mu (i) : Antitone (n i) := fun b a h =>
    Good.le a.2.2.1 b.2.2.1 h.2 i
  apply s.complete
  intro ε hε
  let U (k : D) := {i | dist (m i k) (n i k) < ε}
  have cover : (Set.univ : Set Ω) ⊆ ⋃ k, U k := by
    intro i _
    have ht := squeeze (ml i) (mu i) (hm i) (hn i)
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact Set.mem_iUnion.mpr ⟨k,hk⟩
  have mop : Monotone U := by
    intro j k h i hi
    have mn : m i k ≤ n i k :=
      (low k.1.2.1 k.1.2.2 i).trans (high k.2.2.1 k.2.2.2 i)
    exact lt_of_le_of_lt (BTMetric.dist_le_of_mem_Icc
      ⟨ml i h, mn.trans (mu i h)⟩ ⟨(ml i h).trans mn, mu i h⟩) hi
  obtain ⟨k,hk⟩ := isCompact_univ.elim_directed_cover U
    (fun k => isOpen_lt (s.continuous_dist k.1.2.1 k.2.2.1) continuous_const) cover
    mop.directed_le
  refine ⟨_,k.1.2.1, ?_⟩
  filter_upwards [(s.toDisintegration.le_iff_rep _ _).mp k.1.2.2,
    (s.toDisintegration.le_iff_rep _ _).mp k.2.2.2] with i il iu
  exact le_trans (BTMetric.dist_le_of_mem_Icc ⟨il,iu⟩ ⟨le_rfl, il.trans iu⟩)
    (le_of_lt (hk (Set.mem_univ i)))

variable {s}

private lemma interp_aux (hx : s.Good x) (hy : s.Good y) (t : ℝ) :
    s.Good (interp x y t) ∧ ∀ i, s.rep (interp x y t) i = interp (s.rep x i) (s.rep y i) t := by
  rcases le_total t 0 with ht | ht
  · simp only [interp_of_nonpos _ _ ht]; exact ⟨hx, fun _ => trivial⟩
  rcases le_total 1 t with ht' | ht'
  · simp only [interp_of_one_le _ _ ht']; exact ⟨hy, fun _ => trivial⟩
  have := BTMetric.rankCC (S A)
  refine s.sandwich
    (fun r => (hx.shift (t*r)).inf (hy.shift (t*r-r)))
    (fun r => (hx.shift (t*r)).sup (hy.shift (t*r-r)))
    (fun r => (BT.isLUB_interp x y ht ht').1 (Set.mem_range_self r))
    (fun r => (BT.isGLB_interp x y ht ht').1 (Set.mem_range_self r)) ?_ ?_
  · intro i
    have := BTMetric.rankCC (L i A)
    simp only [(hx.shift _).rep_inf (hy.shift _), hx.rep_shift, hy.rep_shift]
    exact BT.isLUB_interp _ _ ht ht'
  · intro i
    have := BTMetric.rankCC (L i A)
    simp only [(hx.shift _).rep_sup (hy.shift _), hx.rep_shift, hy.rep_shift]
    exact BT.isGLB_interp _ _ ht ht'

lemma Good.interp (hx : s.Good x) (hy : s.Good y) (t : ℝ) :
    s.Good (interp x y t) :=
  (interp_aux hx hy t).1

lemma Good.rep_interp (hx : s.Good x) (hy : s.Good y) (t : ℝ) (i : Ω) :
    s.rep (Langlands.interp x y t) i = Langlands.interp (s.rep x i) (s.rep y i) t :=
  (interp_aux hx hy t).2 i

end Sections

end OAI.NumberTheory.Langlands.LMS
