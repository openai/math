module

public import OAI.NumberTheory.Langlands.Tensor.Tripods.ResultsDefs
import OAI.NumberTheory.Langlands.Tensor.Move

/-! Width bounded by spanning tree length. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Tripods

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


variable {X K : Type} [PseudoMetricSpace X] [Field K] {p : Price X K} {τ : Tariff K}

theorem length_nonneg (e : Finset (X × X)) : 0 ≤ length e :=
  sum_nonneg (fun _ _ => dist_nonneg)

theorem length_mono {e e' : Finset (X × X)} (h : e ⊆ e') : length e ≤ length e' :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => dist_nonneg)

theorem width_tree (law : p.MetricLaw τ)
    {s : Finset X} {e} (span : Spans s e) : p.width τ s ≤ length e := by
  rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using length_nonneg e
  let inside (r : Finset X) := e.filter (fun b => b.1 ∈ r ∧ b.2 ∈ r)
  let good := s.powerset.filter (fun r => r.Nonempty ∧ p.width τ r ≤ length (inside r))
  have init : {a} ∈ good := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha), singleton_nonempty _,
      (law.width_singleton a).trans_le (length_nonneg _)⟩
  obtain ⟨r,hr,mx⟩ := exists_max_image good card ⟨_,init⟩
  obtain ⟨sub,hne,le⟩ := mem_filter.mp hr
  by_cases eq : r = s
  · rw [← eq]
    exact le.trans (length_mono (filter_subset ..))
  have sub := mem_powerset.mp sub
  obtain ⟨x,hx,y,hy,no,pair⟩ := span hne (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  let t := insert y r
  obtain ⟨b,old,new,d⟩ :
      ∃ b, b ∉ inside r ∧ b ∈ inside t ∧ dist b.1 b.2 = dist x y := by
    rcases pair with h|h
    · exact ⟨(x,y), by simp [inside,no], by simp [inside,t,h,hx], rfl⟩
    · exact ⟨(y,x), by simp [inside,no], by simp [inside,t,h,hx], dist_comm ..⟩
  have push : t ∈ good := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),insert_nonempty ..,?_⟩
    have more : insert b (inside r) ⊆ inside t := by
      apply insert_subset new
      intro z hz
      obtain ⟨h,u,v⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,mem_insert_of_mem u,mem_insert_of_mem v⟩
    refine (law.width_insert_le r x y).trans (le_trans ?_ (length_mono more))
    rw [insert_eq_of_mem hx, law.gap_eq,length,sum_insert old,d,add_comm]
    exact add_le_add le_rfl le
  exact False.elim ((Nat.not_succ_le_self r.card) (by simpa [t,no] using mx t push))

theorem sumRule [Nonempty X] (law : p.MetricLaw τ) (na : τ.side = 0) :
    SumRule p := by
  intro s e span w hw α β _ _ F onF t
  obtain ⟨r,hr,sub,le⟩ : ∃ r : Finset X, r.Nonempty ∧ s ⊆ r ∧ p.width τ r ≤ w := by
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨{Classical.ofNonempty},singleton_nonempty _,empty_subset _,
        (law.width_singleton _).trans_le ((length_nonneg e).trans hw)⟩
    · exact ⟨s,hne,Subset.rfl,(width_tree law span).trans hw⟩
  have h := law.sum_le r hr (onF.mono sub) t
  rw [na,mul_zero,add_zero,show (fun a => ∑ᶠ i, t i a) = ∑ i, t i from
    funext (fun a => by simp [finsum_eq_sum_of_fintype])] at h
  exact h.trans (soft_parameter le _)

end OAI.NumberTheory.Langlands.Tensor.Tripods
