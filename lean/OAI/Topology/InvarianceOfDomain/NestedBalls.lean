import OAI.Topology.InvarianceOfDomain.OpenImage
import OAI.Topology.Shrinking.BingCriterion

/-!
The complement of a nested system of disjoint four-dimensional chart balls of vanishing mesh
admits simply connected neighborhoods near the limiting set.
-/

namespace OAI.Topology.InvarianceOfDomain

open Function Set _root_.Topology TopologicalSpace Metric Filter Shrinking

noncomputable section

variable {X : Type} [MetricSpace X] [LocallyPathConnectedSpace X]
    {A U K : Set X} {D : ℕ → Type} [∀ n, Finite (D n)]

omit [LocallyPathConnectedSpace X] in
private lemma simplyConnected_iUnion (c : ℕ → Set X) (v : ∀ n, IsSimplyConnected (c n))
    (p : Directed (· ⊆ ·) c) (o : ∀ n, IsOpen (c n)) : IsSimplyConnected (⋃ n, c n) := by
  apply isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mpr
  have h (S : Set X) (k : IsCompact S) (i : S ⊆ ⋃ n, c n) : ∃ n, S ⊆ c n :=
    k.elim_directed_cover c o i p
  constructor
  · obtain ⟨x, t⟩ := (v 0).nonempty; have m := mem_iUnion.mpr ⟨0, t⟩
    refine ⟨x, m, fun y k => ?_⟩; obtain ⟨n, d⟩ := h {x, y} ((finite_singleton y).insert x |>.isCompact) (by simp [insert_subset_iff, m, k])
    exact ((v n).isPathConnected.joinedIn _ (d (mem_insert ..)) _
        (d (mem_insert_of_mem x rfl))).mono (subset_iUnion c n)
  intro x l b; obtain ⟨n, w⟩ := h (range l) (isCompact_range l.continuous) (range_subset_iff.mpr b)
  obtain ⟨F, c⟩ :=
    (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp (v n)).2 x l (range_subset_iff.mp w)
  exact ⟨F, fun t => mem_iUnion.mpr ⟨n, c t⟩⟩

structure NestedBalls (B : ∀ n, D n → Set X) : Prop where
  chartBall (n i) : IsChartBall 4 (B n i)
  disjoint (n) : Pairwise (Disjoint on B n)
  nested (n) (i : D (n+1)) : ∃ j, B (n+1) i ⊆ interior (B n j)
  shrinks (ε : ℝ) (p : 0 < ε) : ∀ᶠ n in atTop, ∀ i, SmallImage ε id (B n i)

namespace NestedBalls
variable {B : ∀ n, D n → Set X} (p : NestedBalls B)

def limit (B : ∀ n, D n → Set X) := ⋂ n,⋃ i, B n i
include p

omit [LocallyPathConnectedSpace X] in
theorem closed_limit : IsClosed (limit B) :=
  isClosed_iInter (fun n => isClosed_iUnion_of_finite (fun i => (p.chartBall n i).compact.isClosed))

omit [LocallyPathConnectedSpace X] [∀ (n : ℕ), Finite (D n)] in
private theorem antitone_union : Antitone (fun n => ⋃ i, B n i) :=
  antitone_nat_of_succ_le (fun n => iUnion_subset
  (fun i => ((p.nested n i).choose_spec.trans interior_subset).trans (subset_iUnion ..)))

omit [LocallyPathConnectedSpace X] [∀ (n : ℕ), Finite (D n)] in
private theorem subset_or_disjoint {n i} (m : ℕ) (j : D (n+1+m)) :
    B (n+1+m) j ⊆ interior (B n i) ∨ Disjoint (B (n+1+m) j) (interior (B n i)) := by
  induction m with
  | zero =>
    obtain ⟨a, h⟩ := p.nested n j; by_cases k : a = i; exact Or.inl (k ▸ h)
    exact Or.inr ((p.disjoint n k).mono (h.trans interior_subset) interior_subset)
  | succ m ih =>
    obtain ⟨v, t⟩ := p.nested (n+1+m) j
    exact (ih v).imp (fun h => Subset.trans (Subset.trans t interior_subset) h)
      (fun h => h.mono_left (t.trans interior_subset))

private theorem simplyConnected_diff_limit {U : Set X} (u : IsOpen U) (v : IsSimplyConnected U)
    (i : ℕ)
    (h : ∀ (m) (j : D (i+m)), B (i+m) j ⊆ U ∨ Disjoint (B (i+m) j) U) :
    IsSimplyConnected (U \ limit B) := by
  let c (m : ℕ) := U \ ⋃ j, B (i+m) j
  have W : U \ limit B=⋃ n, c n := by
    ext x; constructor
    · rintro ⟨v, f⟩; unfold limit at f; rw [mem_iInter] at f; push Not at f
      obtain ⟨n, nm⟩ := f
      exact mem_iUnion.mpr ⟨n, v, notMem_subset (p.antitone_union (Nat.le_add_left ..)) nm⟩
    intro k; obtain ⟨n, v, t⟩ := mem_iUnion.mp k; exact ⟨v, notMem_subset (iInter_subset _ (i+n)) t⟩
  rw [W]; exact simplyConnected_iUnion c (fun n => by
      simpa [c] using IsChartBall.simplyConnected_diff_finset v u (p.chartBall (i+n))
        (p.disjoint (i+n)) (h n) univ (finite_univ))
    (directed_of_isDirected_le (fun a b h => sdiff_subset_sdiff_right (p.antitone_union (show i + a ≤ i + b from by omega))))
    (fun n => u.sdiff (isClosed_iUnion_of_finite (fun j => (p.chartBall _ j).compact.isClosed)))

theorem simplyConnected_compl [SimplyConnectedSpace X] : SimplyConnectedSpace ↥((limit B)ᶜ) := by
  have h : IsSimplyConnected (univ : Set X) :=
    (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  exact (show IsSimplyConnected
      _ from by simpa only [Set.compl_eq_univ_sdiff] using p.simplyConnected_diff_limit isOpen_univ h 0 fun _ _ => Or.inl (subset_univ _))

private theorem nhds_basis (x) (k : x ∈ limit B) (ε : ℝ) (e : 0 < ε) :
    ∃ V∈𝓝 x, IsOpen V ∧ V ⊆ ball x ε ∧ IsSimplyConnected (V \ limit B) := by
  obtain ⟨n, v⟩ := (p.shrinks ε e).exists
  obtain ⟨i, b⟩ := mem_iUnion.mp (mem_iInter.mp k (n+1))
  obtain ⟨j, t⟩ := p.nested n i
  refine ⟨_, isOpen_interior.mem_nhds (t b), isOpen_interior,
    fun z k => v j _ (interior_subset k) _ (interior_subset (t b)), p.simplyConnected_diff_limit isOpen_interior
      (p.chartBall n j).simplyConnected_interior (n+1) (fun m j => p.subset_or_disjoint m j)⟩

theorem local_connection (c : limit B ⊆ K) (u : K ⊆ closure (K \ limit B)) (x : X) (h : x ∈ K)
    (N : Set X) (m : N∈𝓝 x) :
    ∀ᶠ z in 𝓝 x, ∀ e : z ∉ K,
      ∃ t : Set ↥((limit B)ᶜ), (⟨z, notMem_subset c e⟩ : ↥((limit B)ᶜ)) ∈ t ∧
        IsPreconnected t ∧ t ⊆ Subtype.val ⁻¹' N ∧ (t ∩ (Subtype.val ⁻¹' K)).Nonempty := by
  have H (V : Set X) (v : V∈𝓝 x) (b : V ⊆ N) (e : IsPreconnected (V \ limit B)) (z : X)
      (f : z ∈ V) (d : z ∉ K) : ∃ t : Set ↥((limit B)ᶜ), (⟨z, notMem_subset c d⟩ : ↥((limit B)ᶜ)) ∈ t ∧
        IsPreconnected t ∧ t ⊆ Subtype.val ⁻¹' N ∧ (t ∩ (Subtype.val ⁻¹' K)).Nonempty := by
    let t : Set ↥((limit B)ᶜ) := Subtype.val ⁻¹' V
    refine ⟨t, f, ?_, preimage_mono b, ?_⟩
    · rw [← IsEmbedding.subtypeVal.isPreconnected_image]
      rw [show Subtype.val '' t = V \ limit B from ?_]; exact e
      ext x; constructor
      · rintro ⟨v, t, rfl⟩; exact ⟨t, v.prop⟩
      rintro ⟨v, t⟩; exact ⟨⟨x, t⟩, v, rfl⟩
    obtain ⟨v, v', j, k⟩ := mem_closure_iff_nhds.mp (u h) V v
    exact ⟨⟨v, k⟩, v', j⟩
  by_cases f : x ∈ limit B
  · obtain ⟨ε, i, k⟩ := Metric.mem_nhds_iff.mp m
    obtain ⟨V, l, o, t, a⟩ := p.nhds_basis x f ε i; exact mem_of_superset l (fun x t' d =>
      H V l (t.trans k) a.isPathConnected.isConnected.isPreconnected x t' d)
  obtain ⟨V, ⟨u, h⟩, s⟩ :=
    (path_connected_basis x).mem_iff.mp (inter_mem m (p.closed_limit.compl_mem_nhds f))
  change V ⊆ N∩ _ at s
  filter_upwards [u] with x t
  exact H _ u (s.trans inter_subset_left)
    ((sdiff_eq_left.mpr (disjoint_right.mpr fun x h t => (s t).2 h)).symm ▸
    h.isConnected.isPreconnected) x t

end NestedBalls

end

end OAI.Topology.InvarianceOfDomain
