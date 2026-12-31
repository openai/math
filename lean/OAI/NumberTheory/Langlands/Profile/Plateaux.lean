module

public import OAI.NumberTheory.Langlands.Profile.Splits
public import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Sup-closed profile sets containing local plateaux

Density by approximating continuous profiles uniformly from below.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands
open Set Function _root_.MeasureTheory Filter Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

structure Pleat (D : Profile G → Prop) : Prop where
  zero : D 0
  sup {f g} : D f → D g → D (f ⊔ g)
  clip (z : TimeGroup G) : ∀ U ∈ 𝓝 z, ∀ t : ℝ, 0 < t →
    ∃ q, D q ∧ support q.toFun ⊆ U ∧ (∀ x, q x ≤ t) ∧ (∀ᶠ x in 𝓝 z, q x = t)

variable {D : Profile G → Prop}

theorem Pleat.splits (h : Pleat D) (inf : ∀ ⦃f g⦄, D f → D g → D (f ⊓ g)) : Splits D := by
  intro z U hU t ht
  obtain ⟨q,hq,hu,hb,hz⟩ := h.clip z U hU t ht
  exact ⟨q,hu,hb,hz, fun _ _ ha hb _ => h.sup ha (inf hb hq)⟩

theorem Pleat.approx (h : Pleat D) {f : Profile G} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q, D q ∧ q ≤ f ∧ ∀ x, f x - ε ≤ q x := by
  let P (s : Set (TimeGroup G)) := ∃ q, D q ∧ q ≤ f ∧ ∀ x ∈ s, f x - ε ≤ q x
  suffices j : P (tsupport f) by
    obtain ⟨q,d,l,H⟩ := j
    refine ⟨q,d,l,fun x => ?_⟩
    rcases eq_or_ne (f x) 0 with e | e
    · exact (sub_nonpos.mpr (e.trans_le hε.le)).trans (q.nonneg_apply x)
    exact H x (subset_tsupport _ e)
  refine f.hasCompactSupport.induction_on (p := P)
    ⟨0, h.zero, bot_le, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨q,d,l,H⟩
    exact ⟨q,d,l,fun x hx => H x (hst hx)⟩
  · rintro s t ⟨q,d,l,H⟩ ⟨r,d',l',H'⟩
    exact ⟨_, h.sup d d', sup_le l l', fun x hx =>
      hx.elim (fun h => (H x h).trans le_sup_left) (fun h => (H' x h).trans le_sup_right)⟩
  intro z _
  obtain ⟨a,ma,la⟩ := exists_between (sub_lt_self (f z) hε)
  have l : ∀ᶠ x in 𝓝 z, f x - ε ≤ a :=
    ((hf.sub continuous_const).tendsto z).eventually (ge_mem_nhds ma)
  rcases le_or_gt a 0 with na | pa
  · exact ⟨_, mem_nhdsWithin_of_mem_nhds l, 0, h.zero, bot_le, fun x hx => le_trans hx na⟩
  have hn : ∀ᶠ x in 𝓝 z, a ≤ f x := (hf.tendsto z).eventually (le_mem_nhds la)
  obtain ⟨q,d,s,b,e⟩ := h.clip z _ hn a pa
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (l.and e), q,d,?_,fun x hx => hx.1.trans_eq hx.2.symm⟩
  intro x
  rcases eq_or_ne (q x) 0 with e | e
  · exact e.trans_le (f.nonneg_apply x)
  exact (b x).trans (s e)

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G]

theorem dense_via_compact : Dense {f : Profile G | Continuous f.toFun} := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,s,h,c,i⟩ := f.integrable.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let q : Profile G := ⟨_, (IsSignal.of_continuous c s).sup IsSignal.zero, le_sup_right⟩
  refine ⟨q,c.sup continuous_const,?_⟩
  rw [dist_eq]
  refine lt_of_le_of_lt (le_trans ?_ h) (half_lt_self hε)
  refine integral_mono ((f.integrable.sub q.integrable).norm)
    ((f.integrable.sub i).norm) (fun x => ?_)
  change ‖f x - (g x ⊔ 0)‖ ≤ ‖f x - g x‖
  simpa only [sup_eq_left.mpr (f.nonneg_apply x)] using norm_sup_sub_sup_le_norm (f x) (g x) 0

theorem Pleat.dense (h : Pleat D) : Dense {q | D q} := by
  suffices j : {f : Profile G | Continuous f.toFun} ⊆ closure {q | D q} from
    fun f => closure_minimal j isClosed_closure (dense_via_compact f)
  intro f cf
  obtain ⟨u, _, pu,tu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g d l b using fun n => h.approx cf (pu n)
  refine mem_closure_of_tendsto (f := g) (b := atTop) ?_ (Eventually.of_forall d)
  refine tendsto_of_dominated f (.of_forall fun x => ?_) (.of_forall l)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := f x)).sub tu)
    tendsto_const_nhds (fun n => b n x) (fun n => l n x)

end OAI.NumberTheory.Langlands.Profile
