module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLDistribution
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniqueness at the center

No regularity theorem: instead, a lemma about coset average
distributions with some control on growth along the center.

Suppose two **thin** distributions agree at arbitrarily
fine scales of a subgroup filtration, at each noncentral point.
Then they agree everywhere. First find disagreement descending
points if center-free. Next shrink to a thin tube about center.
-/

@[expose] public section
noncomputable section

open Function Filter
open scoped Pointwise Topology

namespace OAI.NumberTheory.Transcendence.Modularity.JL

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Given a compact open subgroup K and central z, test at zJ
with J shrinking toward the center in K. Thinness means these
values are little-oh of the index. -/
structure Thin (f : G → Subgroup G → ℂ) : Prop extends DistRule f where
  small {K : Subgroup G} (hk : K.IsCO) {z : G} (hz : z ∈ Subgroup.center G)
      {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set G, IsOpen U ∧ (Subgroup.center G : Set G) ⊆ U ∧
      ∀ J : Subgroup G, J.IsCO → J ≤ K → (J : Set G) ⊆ U →
        ‖f z J‖ ≤ ε * J.relIndex K

variable {f f' : G → Subgroup G → ℂ} {K : Subgroup G}

namespace Thin

lemma zero : Thin (fun _ (_ : Subgroup G) => 0) where
  toDistRule := .zero
  small := by
    intros K hk z hz ε he
    exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, by intros; rw [norm_zero]; positivity⟩

lemma dominated (h : Thin f) (hr : DistRule f')
    (bound : ∀ z ∈ Subgroup.center G,
      ∃ B : ℝ, 0 < B ∧ ∀ J : Subgroup G, J.IsCO → ‖f' z J‖ ≤ B * ‖f z J‖) :
    Thin f' := by
  refine ⟨hr, ?_⟩
  intro K hk z hz ε he
  obtain ⟨B, hb, le⟩ := bound z hz
  obtain ⟨U, op, s, w⟩ := h.small hk hz (div_pos he hb)
  refine ⟨U, op, s, fun J hj e i => (le J hj).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (w J hj e i) hb.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hb.ne']

lemma mul (h : Thin f) (a : ℂ) : Thin (fun x K => f x K * a) :=
  h.dominated (h.toDistRule.mul a) (fun _ _ =>
    ⟨‖a‖ + 1, by positivity, fun _ _ => by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)⟩)

lemma sub (h : Thin f) (h' : Thin f') : Thin (fun x K => f x K - f' x K) := by
  refine ⟨h.toDistRule.sub h'.toDistRule, ?_⟩
  intro K hk z hz ε he
  obtain ⟨U, op, s, w⟩ := h.small hk hz (half_pos he)
  obtain ⟨U', op', s', w'⟩ := h'.small hk hz (half_pos he)
  refine ⟨U ∩ U', op.inter op', Set.subset_inter s s', fun J hj e i => (norm_sub_le ..).trans ?_⟩
  refine (add_le_add (w J hj e (i.trans Set.inter_subset_left))
    (w' J hj e (i.trans Set.inter_subset_right))).trans ?_
  rw [← add_mul, add_halves]

variable [IsTopologicalGroup G] [T2Space G]

lemma closed_center : IsClosed (Subgroup.center G : Set G) := by
  have : (Subgroup.center G : Set G) = ⋂ x, {z | x * z = z * x} := by
    ext; simp [Subgroup.mem_center_iff]
  rw [this]
  exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

/-- Bounded distributions give examples: indices tend to infinity
if the center is not open. -/
lemma bounded (h : DistRule f) (hne : ¬ IsOpen (Subgroup.center G : Set G))
    (bound : ∀ z ∈ Subgroup.center G,
      ∃ B : ℝ, ∀ J : Subgroup G, J.IsCO → ‖f z J‖ ≤ B) :
    Thin f := by
  refine ⟨h, ?_⟩
  intro K hk z hz ε he
  obtain ⟨B, le⟩ := bound z hz
  obtain ⟨n, hn⟩ := exists_nat_gt (B/ε)

  let C := Subgroup.center G
  let X := K ⧸ C.subgroupOf K
  have : Infinite X := by
    by_contra! hfin
    have : IsClosed ((C.subgroupOf K : Set K)) := closed_center.preimage continuous_subtype_val
    have : DiscreteTopology X := by infer_instance
    have ho := QuotientGroup.discreteTopology_iff.mp this
    apply hne
    apply C.isOpen_of_mem_nhds (g := 1)
    refine mem_of_superset
      (hk.isOpen.isOpenMap_subtype_val.image_mem_nhds
        (ho.mem_nhds (C.subgroupOf K).one_mem)) ?_
    rintro _ ⟨_, hm, rfl⟩; exact hm

  let x (i : Fin n) : K := (Infinite.natEmbedding X i).out
  let F : Set G := Set.range (fun p : Fin n × Fin n => ((x p.1:G)⁻¹ * x p.2)) \ (C : Set G)
  have ff : F.Finite := (Set.finite_range _).sdiff
  refine ⟨Fᶜ, ff.isClosed.isOpen_compl, fun _ hz e => e.2 hz, ?_⟩
  intro J hj _ s
  have := finite_rcosets K hk hj
  have card : Nat.card (Fin n) ≤ J.relIndex K := by
    apply Nat.card_le_card_of_injective (fun i => (x i:K ⧸ J.subgroupOf K))
    intro i j e
    have hjx := QuotientGroup.eq.mp e
    have center : (x i)⁻¹ * x j ∈ C.subgroupOf K := by
      by_contra hc
      exact s (show (x i:G)⁻¹ * x j ∈ J from hjx) ⟨⟨(i, j), rfl⟩, hc⟩
    have eq := QuotientGroup.eq.mpr center
    exact Fin.ext ((Infinite.natEmbedding X).injective (by simpa [x] using eq))
  refine (le J hj).trans ((div_le_iff₀' he).mp (hn.le.trans (Nat.cast_le.mpr ?_)))
  simpa using card

/-- Vanishing detected on arbitrarily small filtration tests off-center. -/
lemma vanish (h : Thin f)
    (L : ℕ → Subgroup G) (co : ∀ n, (L n).IsCO) (anti : Antitone L)
    (basis : ∀ U ∈ 𝓝 (1:G), ∃ n, (L n : Set G) ⊆ U)
    (tested : ∀ x ∉ Subgroup.center G, ∀ n, ∃ m ≥ n, f x (L m) = 0)
    (hk : K.IsCO) (g : G) : f g K = 0 := by
  -- Any coset with nonzero value meets center.
  have meets (J : Subgroup G) (hj : J.IsCO) (x : G) (hx : f x J ≠ 0) :
      ∃ y ∈ J, x * y ∈ Subgroup.center G := by
    obtain ⟨n, e⟩ := basis _ hj.nhds
    obtain ⟨y, hy, w⟩ := h.toDistRule.branch hj (fun m => L (n+m)) (fun _ => co _)
      e (fun _ => anti (by omega)) hx
    refine ⟨y, hy, ?_⟩
    by_contra hc
    obtain ⟨m, le, zero⟩ := tested _ hc n
    exact w (m-n) (by simpa [Nat.add_sub_cancel' le])
  by_contra ne
  obtain ⟨k, hk', hz⟩ := meets K hk g ne
  let z := g * k
  have ez : f z K = f g K := h.coset hk _ _ hk'
  have pos := norm_pos_iff.mpr ne
  obtain ⟨U, op, s, w⟩ := h.small hk hz (half_pos pos)

  -- Choose J close enough to center, containing the central part.
  let C := K ⊓ Subgroup.center G
  have hc : IsCompact (C : Set G) := hk.isCompact.inter_right closed_center
  have : C.Normal :=
    ⟨fun x hx b => by rw [Subgroup.mem_center_iff.mp hx.2 b, mul_inv_cancel_right]; exact hx⟩
  obtain ⟨v, v', ov, _, hv, hv', w'⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (1:G))) hc (op.preimage continuous_mul)
    (by rintro ⟨a, b⟩ ⟨(rfl : a = 1), hb⟩; simpa using s hb.2)
  obtain ⟨n, hn⟩ := basis _ (inter_mem hk.nhds (ov.mem_nhds (hv rfl)))
  let J := L n ⊔ C
  have e : J ≤ K := sup_le (fun _ hx => (hn hx).1) inf_le_left
  have hj : J.IsCO := hk.of_le
    (J.isOpen_of_mem_nhds (mem_of_superset (co n).nhds
      (show L n ≤ J from le_sup_left))) e
  have sub : (J : Set G) ⊆ U := by
    intro b hb
    obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hb
    exact w' (a := (x, y)) ⟨(hn hx).2, hv' hy⟩

  -- The average is concentrated in a single coset; contradiction.
  have eq := h.toDistRule.isolated hk hj e z (by
    intro x hx xj
    by_contra hne
    obtain ⟨y, hy, mem⟩ := meets J hj _ hne
    rw [mul_assoc, (Subgroup.center G).mul_mem_cancel_left (show z ∈ _ from hz)] at mem
    have xy : x * y ∈ C := ⟨K.mul_mem hx (e hy), mem⟩
    exact xj ((J.mul_mem_cancel_right hy).mp ((show C ≤ J from le_sup_right) xy)))
  have bd : ‖f z J‖ ≤ _ := w J hj e sub
  rw [← eq, ez, norm_mul, Complex.norm_natCast, mul_comm] at bd
  have idx : (0:ℝ) < J.relIndex K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (Nat.cast_ne_zero.mp (ridx_ne hj hk)))
  exact absurd bd (not_le.mpr (mul_lt_mul_of_pos_right (half_lt_self pos) idx))

lemma uniqueness (h : Thin f) (h' : Thin f')
    (L : ℕ → Subgroup G) (co : ∀ n, (L n).IsCO) (anti : Antitone L)
    (basis : ∀ U ∈ 𝓝 (1:G), ∃ n, (L n : Set G) ⊆ U)
    (tested : ∀ x ∉ Subgroup.center G, ∀ n, ∃ m ≥ n, f x (L m) = f' x (L m))
    (hk : K.IsCO) (g : G) : f g K = f' g K :=
  sub_eq_zero.mp ((h.sub h').vanish L co anti basis
    (fun x hx n => (tested x hx n).imp fun _ e => ⟨e.1, sub_eq_zero.mpr e.2⟩) hk g)

end Thin

/-! ### Several places -/

variable {ι : Type} [DecidableEq ι]
  {A : ι → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
  {V W : (∀ i, A i) → (∀ i, Subgroup (A i)) → ℂ}

/-- Thin in each variable when the other tests have normal level. -/
def SliceThin (V : (∀ i, A i) → (∀ i, Subgroup (A i)) → ℂ) : Prop :=
  ∀ d H, (∀ i, (H i).IsCO) → (∀ i, (H i).Normal) → ∀ i,
    Thin (fun x K => V (update d i x) (update H i K))

namespace SliceThin

lemma zero : SliceThin (fun _ (_ : ∀ i, Subgroup (A i)) => 0) :=
  fun _ _ _ _ _ => Thin.zero

variable [Fintype ι]

lemma product {v : ∀ i, A i → Subgroup (A i) → ℂ}
    (h : ∀ i, Thin (v i)) :
    SliceThin (fun d H => ∏ i, v i (d i) (H i)) := by
  intro d H _ _ i
  let a := ∏ j ∈ Finset.univ.erase i, v j (d j) (H j)
  have eq (x K) : (∏ j, v j (update d i x j) (update H i K j)) = v i x K * a := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  simp_rw [eq]
  exact (h i).mul a

variable [∀ i, IsTopologicalGroup (A i)] [∀ i, T2Space (A i)]

lemma uniqueness (h : SliceThin V) (h' : SliceThin W)
    (L : ∀ i, ℕ → Subgroup (A i))
    (co : ∀ i n, (L i n).IsCO)
    (no : ∀ i n, (L i n).Normal)
    (anti : ∀ i, Antitone (L i))
    (basis : ∀ i, ∀ U ∈ 𝓝 (1:A i), ∃ n, (L i n : Set (A i)) ⊆ U)
    (test : ∀ i, A i → Subgroup (A i) → Prop)
    (dense : ∀ i, ∀ x ∉ Subgroup.center (A i), ∀ n, ∃ m ≥ n, test i x (L i m))
    (tested : ∀ d H, (∀ i, test i (d i) (H i)) → V d H = W d H) :
    ∀ d H, (∀ i, (H i).IsCO) → (∀ i, (H i).Normal) → V d H = W d H := by
  suffices ∀ s : Finset ι, ∀ d H, (∀ i, (H i).IsCO) → (∀ i, (H i).Normal) →
      (∀ i ∉ s, test i (d i) (H i)) → V d H = W d H from
    fun d H hc hn => this Finset.univ d H hc hn (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun d H _ _ ht => tested d H (by simpa using ht)
  | @insert i s _ ih =>
    intro d H hc hn ht
    rw [← update_eq_self i d, ← update_eq_self i H]
    apply (h d H hc hn i).uniqueness (h' d H hc hn i)
      (L i) (co i) (anti i) (basis i) _ (hc i)

    intro x hx n
    obtain ⟨m, mn, t⟩ := dense i x hx n
    refine ⟨m, mn, ih _ _ (fun j => ?_) (fun j => ?_) (fun j hj => ?_)⟩
    · by_cases e : j = i
      · subst j; simpa using co i m
      · simpa [e] using hc j
    · by_cases e : j = i
      · subst j; simpa using no i m
      · simpa [e] using hn j
    · by_cases e : j = i
      · subst j; simpa
      · simpa [e] using ht j (by simp [hj, e])

end SliceThin

end OAI.NumberTheory.Transcendence.Modularity.JL
