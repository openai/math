module

public import OAI.NumberTheory.Langlands.Law.Panel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Completeness up to stable approximate isomorphism on countable panels. -/

public section

namespace OAI.NumberTheory.Langlands.Law.Panel

open Filter
open scoped Ac Topology

variable {C A : Ac} [Abel A] [Measured A] [LengthComplete A]

private theorem close_limit (p : ℕ → Panel C A) {s : ℕ → Finset (Arr C)}
    (hs : Tendsto s atTop atTop)
    (h : ∀ n, Close (p n) (p (n+1)) (s n) ((1/2)^n)) :
    ∃ P, ∀ t, ∀ ε > 0, ∀ᶠ n in atTop, Close P (p n) t ε := by
  choose e v using h
  let O := (p 0).obj
  let d (n) (X) : IsoA (O X) ((p n).obj X) :=
    Nat.rec (motive := fun n => IsoA (O X) ((p n).obj X)) (.refl _) (fun n f => f.trans (e n X)) n
  let m {X Y} (f : Mor X Y) n := (d n X).hom ≫ₐ (p n).map f ≫ₐ (d n Y).inv
  have tv {X Y} (f : Mor X Y) : CauchySeq (m f) := by
    apply cauchySeq_of_summable_dist
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_two) ?_
    filter_upwards [hs.eventually (eventually_ge_atTop {(⟨X,Y,f⟩ : Arr C)})] with n hin
    rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
    have k := (Mor.dist_seq_left _ _ ((e n Y).inv ≫ₐ (d n Y).inv)).trans
      (v n f (hin (Finset.mem_singleton_self _)))
    rw [Mor.seq_assoc,IsoA.hom_inv_seq,Mor.seq_assoc] at k
    have k := (Mor.dist_seq_right (d n X).hom _ _).trans k
    rw [← Mor.seq_assoc _ (e n X).hom] at k
    exact k
  choose g hg using fun X Y (f : Mor X Y) => cauchySeq_tendsto_of_complete (tv f)
  refine ⟨⟨O,g _ _⟩,fun t ε r => ?_⟩
  filter_upwards [ (eventually_all_finset t).mpr
    (fun f _ => Metric.tendsto_nhds.mp (hg _ _ f.2.2) ε r)] with n hn
  refine ⟨d n,fun {X Y} f hf => ?_⟩
  have k := (Mor.dist_seq_left _ _ (d n Y).hom).trans (hn ⟨_,_,f⟩ hf).le
  unfold m at k
  rw [Mor.seq_assoc,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,dist_comm] at k
  exact k

variable [Tensor A] [TensorMeasured A]

/-- Completeness for stable approximate isomorphism on panels. -/
theorem complete [Countable (Arr C)] (r : BatteryRich A)
    {I : Type*} {l : Filter I} [l.NeBot] (p : I → Panel C A)
    (h : ∀ s, ∀ ε > 0, ∀ᶠ i in l, ∀ᶠ j in l, Near (p i) (p j) s ε) :
    ∃ P, ∀ s, ∀ ε > 0, ∀ᶠ i in l, Near P (p i) s ε := by
  obtain ⟨s,hs⟩ := exists_seq_tendsto (atTop (α := Finset (Arr C)))
  let R n i j := Near (p i) (p j) (s n) ((1/2)^n)
  let Good n := {i // ∀ᶠ j in l, R n i j}
  have a (n) : ∀ᶠ i in l, ∀ᶠ j in l, R n i j := h _ _ (by positivity)
  have c (n) (x : Good n) : ∃ y : Good (n+1), R n x.val y.val := by
    obtain ⟨i,b,d⟩ := ((a (n+1)).and x.property).exists
    exact ⟨⟨i,b⟩,d⟩
  choose f hf using c
  obtain ⟨i,b⟩ := (a 0).exists
  let k (n) : Good n := Nat.rec (motive := Good) ⟨i,b⟩ f n
  have e (n) := show Near (p (k n).val) (p (k (n+1)).val) (s n) ((1/2)^n)
    from hf n (k n)
  have := r.sequences.countable
  have := batteryFilter.len_neBot A
  obtain ⟨W,w,d⟩ := ((batteryFilter.mass _).and (eventually_countable_forall.mpr e)).exists
  obtain ⟨P,g⟩ := close_limit (fun n => (p (k n).val).amp W) hs d
  refine ⟨P,fun t ε hp => ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, (1/2)^n ≤ ε/2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (ge_mem_nhds (half_pos hp))
  obtain ⟨n,big,Csmall,small⟩ :=
    ((hs.eventually (eventually_ge_atTop t)).and ((g t _ (half_pos hp)).and hsmall)).exists
  filter_upwards [(k n).property] with j jnear
  exact ((Csmall.near.trans (Near.battery r w)).trans (Near.mono jnear big small)).mono
    Finset.Subset.rfl (by rw [add_zero,add_halves])

end OAI.NumberTheory.Langlands.Law.Panel

