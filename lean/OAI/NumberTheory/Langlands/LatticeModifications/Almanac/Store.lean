module

public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Tactic.Linarith

/-!
# Store of cuts

Directed join via a bound on all finite spans.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter Topology

section Store
variable {L : Type*} [Lattice L] [Ranked L] [OrderBot L]
variable {A : Type*} {f : A → L} {B : ℝ}

/-- Upper bound clause in an era. -/
def Stores (f : A → L) (B : ℝ) : Prop :=
  ∀ s : Finset A, rk (s.sup f) ≤ B

variable [MetricSpace L] [RankMetric L]

def store (f : A → L) := limUnder (atTop : Filter (Finset A)) fun s => s.sup f

open scoped RankMetric

variable [CompleteSpace L]

namespace Stores

lemma tends (h : Stores f B) :
    Tendsto (fun s : Finset A => s.sup f) atTop (𝓝 (store f)) := by
  classical
  refine tendsto_nhds_limUnder (CompleteSpace.complete
    (Metric.cauchy_iff.mpr ⟨inferInstance,fun ε e => ?_⟩))
  let R := Set.range fun s : Finset A => rk (s.sup f)
  have hb : BddAbove R := ⟨B, by rintro _ ⟨s,rfl⟩; exact h s⟩
  obtain ⟨_, ⟨s,rfl⟩,hs⟩ := (lt_csSup_iff hb (Set.range_nonempty _)).mp
    (sub_lt_self _ (half_pos e))
  refine ⟨{x | dist (s.sup f) x < ε/2},
    mem_map.mpr ((eventually_ge_atTop s).mono fun a g => ?_), ?_⟩
  · change dist (s.sup f) (a.sup f) < _
    rw [dist_eq_rdist, rdist_of_le (Finset.sup_mono g)]
    have : rk (a.sup f) ≤ sSup R := le_csSup hb ⟨_,rfl⟩
    linarith
  · rintro x (hx : dist _ _ < _) y (hy : dist _ _ < _)
    linarith [dist_triangle x (s.sup f) y, dist_comm x (s.sup f)]

lemma bound (h : Stores f B) : rk (store f) ≤ B :=
  le_of_tendsto (continuous_rk.continuousAt.tendsto.comp h.tends) (Eventually.of_forall h)

lemma upper (h : Stores f B) (a : A) : f a ≤ store f := by
  classical
  refine ge_of_tendsto h.tends ((eventually_ge_atTop {a}).mono fun s hs => ?_)
  exact Finset.le_sup (hs (Finset.mem_singleton_self _))

lemma least (h : Stores f B) {k} (g : ∀ a, f a ≤ k) : store f ≤ k := by
  classical
  exact le_of_tendsto h.tends (Eventually.of_forall fun s => Finset.sup_le fun a _ => g a)

omit [MetricSpace L] [RankMetric L] [CompleteSpace L] in
lemma of_bound {k} (g : ∀ a, f a ≤ k) (e : rk k ≤ B) : Stores f B :=
  fun _ => (rk_mono (Finset.sup_le fun _ _ => g _)).trans e

lemma closed (h : Stores f B) {S : Set L} (c : IsClosed S)
    (b : ⊥ ∈ S) (s : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (a : ∀ x, f x ∈ S) :
    store f ∈ S := by
  classical
  refine c.mem_of_tendsto h.tends (Eventually.of_forall fun t => ?_)
  induction t using Finset.induction with
  | empty => exact b
  | @insert i t _ ih =>
    rw [Finset.sup_insert]
    exact s _ (a i) _ ih

end Stores

end Store

section Rail
variable {L M : Type*} [Lattice L] [Ranked L] [OrderBot L]
  [Lattice M] [Ranked M] [OrderBot M]

/-- Requirements on the observation map between spaces of cuts. -/
structure Rail (f : L → M) (c : ℝ) : Prop where
  pos : 0 < c
  bot : f ⊥ = ⊥
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  rank (x) : rk (f x) = rk x * c

namespace Rail
variable {f : L → M} {c : ℝ} (h : Rail f c)
include h

lemma gap_eq (x y) : gap (f x) (f y) = gap x y * c := by
  rw [Langlands.gap_eq, ← h.sup, h.rank, h.rank, ← sub_mul, ← Langlands.gap_eq]

lemma le_iff {x y} : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, h.gap_eq, mul_eq_zero]
  simp [h.pos.ne']

lemma mono : Monotone f := fun _ _ => h.le_iff.mpr

lemma injective : Function.Injective f :=
  fun _ _ e => le_antisymm (h.le_iff.mp e.le) (h.le_iff.mp e.ge)

lemma finset_sup {A : Type*} (s : Finset A) (k : A → L) :
    f (s.sup k) = s.sup (f ∘ k) := by
  classical
  induction s using Finset.induction with
  | empty => exact h.bot
  | @insert _ _ _ ih =>
    rw [Finset.sup_insert, h.sup, ih, Finset.sup_insert]
    rfl

variable [MetricSpace L] [RankMetric L] [MetricSpace M] [RankMetric M]

lemma dist_eq (x y) : dist (f x) (f y) = dist x y * c := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, h.gap_eq, h.gap_eq, add_mul]

lemma lipschitz : LipschitzWith ⟨c,h.pos.le⟩ f :=
  .of_dist_le_mul fun x y => (h.dist_eq x y).trans_le (mul_comm _ _).le

lemma continuous : Continuous f := h.lipschitz.continuous

lemma closedMap [CompleteSpace L] : IsClosedMap f := by
  have g : AntilipschitzWith ⟨_,inv_nonneg.mpr h.pos.le⟩ f :=
    .of_le_mul_dist fun x y => by
      change _ ≤ c⁻¹ * _
      rw [h.dist_eq, mul_comm, mul_assoc, mul_inv_cancel₀ h.pos.ne', mul_one]
  exact (g.isClosedEmbedding h.lipschitz.uniformContinuous).isClosedMap

end Rail
end Rail
end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
