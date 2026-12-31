module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
public import OAI.NumberTheory.Langlands.LMS.Family
import OAI.NumberTheory.Langlands.LMS.HeightAPI
import OAI.NumberTheory.Langlands.LMS.Grading
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Density of the finite-degree locus
-/

namespace OAI.NumberTheory.Langlands.LMS.Height

open Filter Set

variable {C : Ac} [Tensor C] [Rows C] {G : LMS C} {I : Type*}
  {n : I → ℝ} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
  (H : G.Height n L R) {A B : Row C}

private theorem lat {x y : G A} (hx : H.d x ≠ ⊥) (hy : H.d y ≠ ⊥) :
    H.d (x ⊔ y) ≠ ⊥ ∧ H.d (x ⊓ y) ≠ ⊥ :=
  EReal.add_ne_bot_iff.mp (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hx, hy⟩) (H.supermod _ x y))

private theorem scl (A : Row C) (a) : H.d (shift (0 : G A) a) ≠ ⊥ := by
  rw [H.d_shift, H.d_zero, zero_add]
  exact EReal.coe_ne_bot _

private theorem mul_iff {t : ℝ} (ht : 0 < t) {x : EReal} : (t : EReal) * x ≠ ⊥ ↔ x ≠ ⊥ := by
  rw [EReal.mul_ne_bot]
  simp [ht.not_ge, ht.le]

private theorem sum_iff (h : A.Same B) (x : G A) (y : G B) :
    H.d (G.sum h x y) ≠ ⊥ ↔ H.d x ≠ ⊥ ∧ H.d y ≠ ⊥ := by
  rw [← mul_iff h.sum.dim_pos, H.d_sum, EReal.add_ne_bot_iff,
    mul_iff A.dim_pos, mul_iff B.dim_pos]

private theorem slice (h : A.Same B) {z : G h.sum} (hz : H.d z ≠ ⊥) {t} (ht : 0 ≤ t) :
    H.d (G.proj h (chop 0 z t)) ≠ ⊥ ∧ H.d (G.rest h (chop 0 z t)) ≠ ⊥ := by
  have ch : H.d (chop 0 z t) ≠ ⊥ := (H.lat (H.lat hz (H.scl _ _)).2 (H.scl _ _)).1
  have k := H.lat ch ((H.sum_iff h _ _).mpr ⟨H.scl _ (-t), H.scl _ t⟩)
  have l : G.sum h (shift 0 (-t)) (shift 0 (-t)) ≤ chop 0 z t := by
    simpa only [G.sum_shift, G.sum_zero_zero] using le_chop 0 z t
  have u : chop 0 z t ≤ G.sum h (shift 0 t) (shift 0 t) := by
    simpa only [G.sum_shift, G.sum_zero_zero] using chop_le 0 z ht
  rw [G.sup_sum_cut h l u, G.inf_sum_cut h l u, H.sum_iff, H.sum_iff] at k
  exact ⟨k.1.1, k.2.2⟩

private theorem slice_lim {f : G A → G B} (cf : Continuous f) {x : G A}
    (hx : x ∈ closure {z | H.d z ≠ ⊥}) (ok : ∀ z, H.d z ≠ ⊥ →
      ∀ t, 0 ≤ t → H.d (f (chop 0 z t)) ≠ ⊥) :
    f x ∈ closure {z | H.d z ≠ ⊥} := by
  refine closure_minimal ?_ (isClosed_closure.preimage cf) hx
  intro x h
  exact mem_closure_of_tendsto (cf.continuousAt.tendsto.comp (tendsto_chop 0 x))
    ((eventually_ge_atTop _).mono (ok x h))

public theorem dense_of_generates (gen : G.Generates fun x => H.d x ≠ ⊥) (A) :
    Dense {x : G A | H.d x ≠ ⊥} := by
  let _ (B) := BTMetric.topologicalLattice (G B)
  let U : G.Subsys :=
    { has := fun x => x ∈ closure {z | H.d z ≠ ⊥}
      zero := fun _ => subset_closure (show H.d _ ≠ ⊥ by simp [H.d_zero])
      act := fun hx i => MapsTo.closure
        (fun _ h => show H.d _ ≠ ⊥ by rwa [H.d_act]) (G.continuous_act i) hx
      shift := fun hx t => MapsTo.closure
        (fun x h => show H.d (shift x t) ≠ ⊥ by
          rw [H.d_shift, EReal.add_ne_bot_iff]
          exact ⟨h, EReal.coe_ne_bot _⟩)
        (BTMetric.continuous_shift.comp (continuous_id.prodMk continuous_const)) hx
      sum := fun hx hy h => map_mem_closure₂ (G.continuous_sum h) hx hy
        (fun _ a _ b => (H.sum_iff h _ _).mpr ⟨a, b⟩)
      mul := fun hx hy => map_mem_closure₂ (G.continuous_mul _ _) hx hy (fun x a y b =>
        ne_bot_of_le_ne_bot (by
          rw [EReal.add_ne_bot_iff, EReal.add_ne_bot_iff]
          exact ⟨⟨a, b⟩, EReal.coe_ne_bot _⟩) (H.le_d_mul x y))
      sup := fun hx hy => map_mem_closure₂ continuous_sup hx hy
        (fun _ a _ b => (H.lat a b).1)
      inf := fun hx hy => map_mem_closure₂ continuous_inf hx hy
        (fun _ a _ b => (H.lat a b).2)
      proj := fun h _ hx => H.slice_lim (G.continuous_proj h) hx
        (fun _ hz _ ht => (H.slice h hz ht).1)
      rest := fun h _ hx => H.slice_lim (G.continuous_rest h) hx
        (fun _ hz _ ht => (H.slice h hz ht).2)
      closed := fun _ => isClosed_closure }
  intro x
  exact gen U (fun _ _ h => subset_closure h) x

end OAI.NumberTheory.Langlands.LMS.Height
