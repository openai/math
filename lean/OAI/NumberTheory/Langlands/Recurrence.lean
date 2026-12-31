module

public import OAI.NumberTheory.Langlands.Profile.Mean
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Recurrence in central time

For the use of fc:alignment:recurrence.

For a unitary representation with a compact approximate identity, the images
of these compact operators give a dense set whose members each have relatively
compact orbit under the center. We obtain strong recurrence of any fixed central
element.

Applied to the height flow after Bessel; we take a time whose powers correspond
to amplifications by powers of 2. Thus no rounding to integers or premise of a
spectral decomposition is needed.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter Topology TopologicalSpace

namespace HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] (V : HilbRep G)

/-- Recurrence by taking differences. -/
theorem recurrent_of_orbit_gen (hu : V.Unitary) (g : G)
    {ι : Type*} [Countable ι] (v : ι → V) (hv : DenseRange v)
    (h : ∀ i, ∃ K : Set V, IsCompact K ∧ ∀ n : ℕ, V.ρ (g ^ n) (v i) ∈ K) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ x : V, Tendsto (fun n => V.ρ (g ^ k n) x) atTop (𝓝 x) := by
  choose K hc hmem using h
  let s (n : ℕ) (i : ι) := V.ρ (g ^ n) (v i)
  obtain ⟨a, _, j, hj, hj'⟩ := (isCompact_univ_pi hc).tendsto_subseq
    (show ∀ n, s n ∈ Set.univ.pi K from fun n i _ => hmem i n)
  let m n := n + j n
  let k n := j (m n) - j n
  have hm (n) : n + j n ≤ j (m n) := hj.id_le _
  have hm' : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n (j n)) tendsto_id
  have hk (n) : n ≤ k n := Nat.le_sub_of_add_le (hm n)
  have HD (y : G) (x z : V) : dist (V.ρ y x) (V.ρ y z) = dist x z :=
    (hu.iso y).isometry.dist_eq x z
  have hi (i : ι) : Tendsto (fun n => V.ρ (g ^ k n) (v i)) atTop (𝓝 (v i)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ha := tendsto_pi_nhds.mp hj' i
    have hh := (ha.comp hm').dist ha
    rw [dist_self] at hh
    refine hh.congr (fun n => ?_)
    dsimp only [Function.comp_apply, s]
    symm
    rw [← HD (g ^ j n), ← V.ρ_mul, ← pow_add]
    rw [show j n + k n = j (m n) by have := hm n; dsimp [k]; omega]
  refine ⟨k, tendsto_atTop_mono hk tendsto_id, fun x => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨i,hx⟩ := hv.exists_dist_lt x he'
  filter_upwards [Metric.tendsto_nhds.mp (hi i) _ he'] with n hn
  refine (dist_triangle4 _ (V.ρ (g ^ k n) (v i)) (v i) _).trans_lt ?_
  rw [HD, dist_comm (v i) x]
  linarith

theorem recurrent_of_compact_approx (hu : V.Unitary) (g : G)
    (T : ℕ → V →L[ℂ] V)
    (hT : ∀ i, IsCompactOperator (T i))
    (happrox : ∀ x, Tendsto (fun i => T i x) atTop (𝓝 x))
    (hcomm : ∀ i (n : ℕ) x, V.ρ (g ^ n) (T i x) = T i (V.ρ (g ^ n) x)) :
    SeparableSpace V ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ x : V, Tendsto (fun n => V.ρ (g ^ k n) x) atTop (𝓝 x) := by
  let U i (n : ℕ) := T i '' Metric.closedBall 0 (n : ℝ)
  have hc (i n) : IsCompact (closure (U i n)) :=
    IsCompactOperator.isCompact_closure_image_closedBall
      (f := (T i).toLinearMap) (hT i) _
  have hsep : IsSeparable (⋃ i, ⋃ n, U i n) :=
    .iUnion fun i => .iUnion fun n => (hc i n).isSeparable.mono subset_closure
  obtain ⟨s,hsub,hct,hs⟩ := hsep.exists_countable_dense_subset
  have hd : Dense s := by
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    apply isClosed_closure.mem_of_tendsto (happrox x)
    refine .of_forall fun i => hs (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, x, ?_, rfl⟩⟩)
    simpa using hn.le
  have := hct.to_subtype
  have hdr : DenseRange (Subtype.val : s → V) := by simpa [DenseRange] using hd
  refine ⟨⟨s,hct,hd⟩, V.recurrent_of_orbit_gen hu g _ hdr ?_⟩
  rintro ⟨y,hy⟩
  change ∃ _, _ ∧ ∀ n : ℕ, V.ρ (g ^ n) y ∈ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hy)
  obtain ⟨n,x,hx,rfl⟩ := Set.mem_iUnion.mp hi
  refine ⟨_, hc i n, fun k => subset_closure ?_⟩
  rw [hcomm]
  refine ⟨_, ?_, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right, hu _ _] using hx

end HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (V : HilbRep (TimeGroup G)) {g : TimeGroup G}

theorem Profile.mean_central (p : Profile G) (hg : ∀ z, Commute g z) (x : V) :
    V.ρ g (p.mean V x) = p.mean V (V.ρ g x) := by
  rw [p.mean_apply, p.mean_apply, ← (V.ρ g).integral_comp_comm (p.mean_integrable V x)]
  congr; ext z
  rw [ContinuousLinearMap.map_smul_of_tower, ← V.ρ_mul, (hg _).eq, V.ρ_mul]

theorem HilbRep.recurrent_of_compact_means (hu : V.Unitary) (hg : ∀ z, Commute g z)
    (P : ℕ → Profile G)
    (hp : ∀ i, 0 < (P i).mass)
    (hc : ∀ i, IsCompactOperator ((P i).mean V))
    (hs : ∀ U ∈ 𝓝 1, ∀ᶠ i in atTop, Function.support (P i) ⊆ U) :
    SeparableSpace V ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ x : V, Tendsto (fun n => V.ρ (g ^ k n) x) atTop (𝓝 x) := by
  refine V.recurrent_of_compact_approx hu g
    (fun i => (P i).mass⁻¹ • (P i).mean V) (fun i => (hc i).smul _)
    (Profile.tendsto_mean V P (.of_forall hp) hs) ?_
  intro i n x
  simp only [smul_apply, ContinuousLinearMap.map_smul_of_tower]
  rw [Profile.mean_central _ _ (fun z => (hg z).pow_left n)]

end OAI.NumberTheory.Langlands
