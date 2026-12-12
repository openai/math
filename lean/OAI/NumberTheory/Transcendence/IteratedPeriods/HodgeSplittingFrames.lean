module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeSplitting
public import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RJordan

/-!
# Choosing Hodge splitting frames

Finite projector formulas and multilinearity of the determinant produce
splitting frames with a uniform positive determinant bound. When the
Hodge action varies continuously, the frame can be continued locally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix Filter
open scoped Topology

variable {n : Type} [DecidableEq n] [Fintype n]
  {wt : n → ℕ} {hod : HT → GL n ℂ}

/-! ## Projector formulas uniform on bounded supports -/

private lemma span_of_independent {ι κ : Type} [Fintype κ] (v : κ → ι → ℂ)
    (hv : LinearIndependent ℂ v) :
    Submodule.span ℂ (Set.range fun i j => v j i) = ⊤ := by
  classical
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (bot_unique (fun f hf => ?_))
  obtain ⟨a, rfl⟩ := (dotProductEquiv ℂ κ).surjective f
  rw [Submodule.mem_dualAnnihilator] at hf
  suffices a = 0 by rw [this, map_zero]; exact zero_mem _
  apply funext
  apply Fintype.linearIndependent_iff.mp hv
  funext i
  rw [Finset.sum_apply]
  exact hf _ (Submodule.subset_span (Set.mem_range_self i))

lemma exists_projector_formula (n : Type) [DecidableEq n] [Fintype n] (s : Finset (ℤ × ℤ))
    (A : Set (ℤ × ℤ)) :
    ∃ (U : Finset HT) (c : HT → ℂ), ∀ hod : HT → GL n ℂ,
      Exhausts hod → hodgeSupport hod ⊆ s →
      hodgeProjector hod A = ∑ t ∈ U, c t • (hod t).val := by
  have span := span_of_independent _
    (linearIndependent_hodgeChar.comp (fun j : s => j.val) Subtype.val_injective)
  have h := span.ge (Submodule.mem_top : (fun j : s => A.indicator 1 j.val) ∈ _)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨c.support, c, fun hod exh bd => exh.ext ?_⟩
  intro j x hx
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  have js := bd ((mem_hodgeSupport hod j).mpr ((Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩))
  have e := congrFun hc ⟨j, js⟩
  rw [Finsupp.sum, Finset.sum_apply] at e
  change ∑ t ∈ c.support, c t * hodgeChar j t = A.indicator 1 j at e
  simp_rw [hodgeProjector_piece _ hx, sum_mulVec, smul_mulVec,
    mem_hodgeSpace.mp hx, smul_smul, ← Finset.sum_smul, e]

/-! ## Picking columns -/

private def projectorColumns (hod : HT → GL n ℂ) (p : n → ℤ × ℤ) : Matrix n n ℂ :=
  .of fun i j => hodgeProjector hod {p j} i j

private lemma projectorColumns_col (hod : HT → GL n ℂ) (p : n → ℤ × ℤ) (j : n) :
    (projectorColumns hod p).col j = hodgeProjector hod {p j} *ᵥ Pi.single j 1 := by
  simp
  rfl

private lemma exists_projectorColumns_large_det (h : Exhausts hod) (s : Finset (ℤ × ℤ)) (hs : hodgeSupport hod ⊆ s) :
    ∃ p : n → ℤ × ℤ, ((Fintype.piFinset (fun _ : n => s)).card + 1 : ℝ)⁻¹ <
      ‖(projectorColumns hod p).det‖ := by
  let g := fun (j : n) (v : ℤ × ℤ) => hodgeProjector hod {v} *ᵥ Pi.single j 1
  have sumg : (fun j => ∑ v ∈ s, g j v) = (1 : Matrix n n ℂ) := by
    funext j
    rw [sum_hodgeProjector_of_mem]
    · funext i
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · apply hodgeRegion_mono hod hs
      rw [h.region_support]
      trivial
  let t := Fintype.piFinset (fun _ : n => s)
  have expand : (1 : Matrix n n ℂ).det = ∑ p ∈ t, (projectorColumns hod p).det := by
    have e := detRowAlternating.toMultilinearMap.map_sum_finset g (fun _ => s)
    rw [sumg] at e
    refine e.trans (Finset.sum_congr rfl fun p _ => ?_)
    have eq : (fun j => g j (p j)) = (projectorColumns hod p)ᵀ :=
      funext fun j => (projectorColumns_col hod p j).symm
    rw [eq]
    exact det_transpose _
  by_contra! low
  apply lt_irrefl (1 : ℝ)
  calc
    1 = ‖(1 : Matrix n n ℂ).det‖ := by simp
    _ ≤ ∑ _p ∈ t, (t.card + 1 : ℝ)⁻¹ := by
      rw [expand]
      exact (norm_sum_le ..).trans (Finset.sum_le_sum fun p _ => low p)
    _ < 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_lt_one (by positivity)]
      simp

-- Adaptedness constrains *both* indices of a projector entry.

private lemma projectorColumns_mem_hodgeSpace (h : IsWeightAdapted hod wt) (p : n → ℤ × ℤ) (j : n) :
    (projectorColumns hod p).col j ∈ hodgeSpace hod (p j) := by
  rw [projectorColumns_col, ← hodgeRegion_singleton]
  exact h.isMHS.exhausts.project_mem _ _

private lemma projectorColumns_bidegree_bounds (h : IsWeightAdapted hod wt) {p : n → ℤ × ℤ} {i j : n}
    (hne : projectorColumns hod p i j ≠ 0) :
    -(wt i : ℤ) ≤ (p j).1 + (p j).2 ∧
    (p j).1 + (p j).2 ≤ -(wt j : ℤ) ∧
    (p j).1 ≤ 0 := by
  have hv := projectorColumns_mem_hodgeSpace h p j
  have hnz : (projectorColumns hod p).col j ≠ 0 := fun e => hne (congrFun e i)
  refine ⟨le_of_not_gt fun hi => hne ?_, ?_, ?_⟩
  · have hw := (hodgeSystem hod).hodgePiece_le_W id _ hv
    exact (h.mem_W _ _).mp hw i hi
  · let s := {x : ℤ × ℤ | x.1 + x.2 ≤ -(wt j : ℤ)}
    have hj : Pi.single j 1 ∈ hodgeRegion hod s := by
      refine (h.mem_W (-(wt j : ℤ)) _).mpr fun k hk => Pi.single_eq_of_ne ?_ _
      rintro rfl
      exact lt_irrefl _ hk
    change p j ∈ s
    by_contra hp
    have := map_hodgeProjector_le hod s {p j} ⟨_, hj, (projectorColumns_col hod p j).symm⟩
    rw [Set.inter_singleton_eq_empty.mpr hp, hodgeRegion_empty] at this
    exact hnz (Submodule.mem_bot _ |>.mp this)
  · by_contra! hi
    have : (projectorColumns hod p).col j ∈ hodgeF hod 1 :=
      (hodgeSystem hod).anti_F id (show 1 ≤ (p j).1 by omega)
        ((hodgeSystem hod).hodgePiece_le_F id _ hv)
    rw [h.F_one, Submodule.mem_bot] at this
    exact hnz this

-- As in the conjugation permutation argument, the sandwich inequalities along any permutation
-- contributing to the determinant have to collapse to equalities.
private lemma exists_hodgeBidegree_of_isUnit (h : IsWeightAdapted hod wt) {p : n → ℤ × ℤ}
    (u : IsUnit (projectorColumns hod p)) :
    ∃ d : n → ℕ, hodgeBidegree wt d = p := by
  obtain ⟨σ, hσ⟩ := MumfordTate.Spec.perm_ne_zero u
  have b i := projectorColumns_bidegree_bounds h (hσ i)
  have le (i) : wt i ≤ wt (σ i) := by have := b i; omega
  have same := (Finset.sum_eq_sum_iff_of_le (fun i _ => le i)).mp
    (Equiv.sum_comp σ wt).symm
  use fun i => (-(p i).1).toNat
  funext i
  have := same i (Finset.mem_univ i)
  have := b i
  apply Prod.ext <;> simp only [hodgeBidegree] <;> omega

private lemma exists_splitting_of_projectorColumns (h : IsWeightAdapted hod wt) (s : Finset (ℤ × ℤ))
    (hs : hodgeSupport hod ⊆ s) :
    ∃ (d : n → ℕ) (g : GL n ℂ), IsHodgeSplitting hod wt d g ∧
      ((Fintype.piFinset (fun _ : n => s)).card + 1 : ℝ)⁻¹ < ‖g.val.det‖ ∧
      g.val = projectorColumns hod (hodgeBidegree wt d) := by
  obtain ⟨p, hi⟩ := exists_projectorColumns_large_det h.isMHS.exhausts s hs
  have u : IsUnit (projectorColumns hod p) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (norm_pos_iff.mp ((by positivity : 0 < (_ : ℝ)).trans hi)))
  obtain ⟨d, rfl⟩ := exists_hodgeBidegree_of_isUnit h u
  exact ⟨d, u.unit, projectorColumns_mem_hodgeSpace h _, hi, rfl⟩

/-- For an adapted action there exists a splitting frame. -/
lemma IsWeightAdapted.split (h : IsWeightAdapted hod wt) : ∃ d g, IsHodgeSplitting hod wt d g := by
  obtain ⟨d, g, hg, _⟩ := exists_splitting_of_projectorColumns h _ (by rfl)
  exact ⟨d, g, hg⟩

lemma exists_finite_hodgeSupport (wt : n → ℕ) :
    ∃ s : Finset (ℤ × ℤ), ∀ hod, IsWeightAdapted hod wt → hodgeSupport hod ⊆ s := by
  use (Fintype.piFinset fun i => Finset.Iic (wt i)).biUnion
    (fun d => Finset.univ.image (hodgeBidegree wt d))
  intro hod h p hp
  obtain ⟨d, g, s⟩ := h.split
  refine Finset.mem_biUnion.mpr ⟨d, Fintype.mem_piFinset.mpr
    (fun i => Finset.mem_Iic.mpr (s.le_weight h i)), ?_⟩
  by_contra hn
  apply (mem_hodgeSupport _ _).mp hp
  exact bot_unique (s.space_le _ (fun i e => (hn
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)).elim))

/-- Quantitative splitting lemma. A uniform strictly positive lower bound for the
determinant, with the entries given by Deligne projectors of the action.
Use with `IsHodgeSplitting.le_weight` (hence only finitely many choices of `d`) and
`exists_projector_formula_of_adapted` below. -/
lemma exists_splitting_frame_with_det_bound (wt : n → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ hod, IsWeightAdapted hod wt →
      ∃ d g, IsHodgeSplitting hod wt d g ∧ c ≤ ‖g.val.det‖ ∧
        ∀ i j, g.val i j = hodgeProjector hod {hodgeBidegree wt d j} i j := by
  obtain ⟨s, hs⟩ := exists_finite_hodgeSupport wt
  refine ⟨((Fintype.piFinset (fun _ : n => s)).card + 1 : ℝ)⁻¹, by positivity, fun hod h => ?_⟩
  obtain ⟨d, g, S, e, mat⟩ := exists_splitting_of_projectorColumns h s (hs hod h)
  refine ⟨d, g, S, e.le, fun i j => ?_⟩
  rw [mat]
  rfl

lemma exists_projector_formula_of_adapted (wt : n → ℕ) (A : Set (ℤ × ℤ)) :
    ∃ (U : Finset HT) (c : HT → ℂ), ∀ hod, IsWeightAdapted hod wt →
      hodgeProjector hod A = ∑ t ∈ U, c t • (hod t).val := by
  obtain ⟨s, hs⟩ := exists_finite_hodgeSupport wt
  obtain ⟨U, c, h⟩ := exists_projector_formula n s A
  exact ⟨U, c, fun hod a => h hod a.isMHS.exhausts (hs hod a)⟩

/-! ## Moving frames -/

open scoped Matrix.Norms.Operator in
/-- Local continuous motion of splitting frames. On this neighborhood the entries
of the frame can even be taken polynomial in the matrix entries (as the proof shows). -/
lemma IsHodgeSplitting.continue {d : n → ℕ} {g : GL n ℂ} (s : IsHodgeSplitting hod wt d g) (h : IsWeightAdapted hod wt) :
    ∃ (V : Set (HT → GL n ℂ)) (f : (HT → GL n ℂ) → GL n ℂ),
      V ∈ 𝓝 hod ∧ ContinuousOn f V ∧ f hod = g ∧
      ∀ H ∈ V, IsWeightAdapted H wt → IsHodgeSplitting H wt d (f H) := by
  choose U c P using fun j => exists_projector_formula_of_adapted wt {hodgeBidegree wt d j}
  let proj (H : HT → GL n ℂ) j := ∑ t ∈ U j, c j t • (H t).val
  let G H := Matrix.of (fun i j => (proj H j *ᵥ g.val.col j) i)
  have col H (a : IsWeightAdapted H wt) j : (G H).col j =
      hodgeProjector H {hodgeBidegree wt d j} *ᵥ g.val.col j := by
    rw [P j H a]
    rfl
  have here : G hod = g.val := by
    ext i j
    change (G hod).col j i = _
    rw [col hod h, hodgeProjector_of_mem]
    · rfl
    rw [hodgeRegion_singleton]
    exact s j
  have cont : Continuous G := by
    have q j : Continuous (fun H => proj H j) := by unfold proj; fun_prop
    exact continuous_matrix fun i j => (continuous_apply i).comp
      ((q j).matrix_mulVec (continuous_const (y := g.val.col j)))
  let V := {H | IsUnit (G H)}
  have h₀ : hod ∈ V := by change IsUnit _; rw [here]; exact g.isUnit
  classical
  let f := fun H => if a : IsUnit (G H) then a.unit else 1
  have E H (a : H ∈ V) : (f H).val = G H := by
    rw [show f H = _ from dite_eq_left a]
    rfl
  refine ⟨V, f, (Units.isOpen.preimage cont).mem_nhds h₀, ?_, ?_, ?_⟩
  · exact Units.isOpenEmbedding_val.isEmbedding.continuousOn_iff.mpr
      (cont.continuousOn.congr E)
  · exact Units.ext ((E hod h₀).trans here)
  · intro H hV a j
    rw [E H hV, col H a, ← hodgeRegion_singleton]
    exact a.isMHS.exhausts.project_mem _ _

/-- Limit version of frame continuation. -/
lemma IsWeightAdapted.split_tendsto {ι : Type*} {l : Filter ι} {H : ι → HT → GL n ℂ}
    (h : IsWeightAdapted hod wt) (a : ∀ᶠ i in l, IsWeightAdapted (H i) wt) (c : Tendsto H l (𝓝 hod)) :
    ∃ d g, ∃ (f : ι → GL n ℂ), IsHodgeSplitting hod wt d g ∧ Tendsto f l (𝓝 g) ∧
      ∀ᶠ i in l, IsHodgeSplitting (H i) wt d (f i) := by
  obtain ⟨d, g, s⟩ := h.split
  obtain ⟨V, F, v, cf, rfl, split⟩ := s.continue h
  refine ⟨d, _, F ∘ H, s, (cf.continuousAt v).tendsto.comp c, ?_⟩
  filter_upwards [a, c v] with i hi hv using split _ hv hi

/-- Locally (relative to `s`), splitting frames moving continuously. -/
lemma exists_continuous_splitting_frame {X : Type*} [TopologicalSpace X] {H : X → HT → GL n ℂ}
    {s : Set X} {x : X}
    (hx : x ∈ s) (a : ∀ y ∈ s, IsWeightAdapted (H y) wt) (c : ContinuousOn H s) :
    ∃ t, t ∈ 𝓝[s] x ∧ t ⊆ s ∧ ∃ d, ∃ (f : X → GL n ℂ),
      ContinuousOn f t ∧ ∀ y ∈ t, IsHodgeSplitting (H y) wt d (f y) := by
  obtain ⟨d, g, sp⟩ := (a x hx).split
  obtain ⟨V, F, v, cf, _, split⟩ := sp.continue (a x hx)
  refine ⟨s ∩ H ⁻¹' V, ?_, Set.inter_subset_left, d, F ∘ H, ?_, ?_⟩
  · exact inter_mem self_mem_nhdsWithin (c x hx v)
  · exact cf.comp (c.mono Set.inter_subset_left) (fun _ hy => hy.2)
  · exact fun y hy => split _ hy.2 (a y hy.1)

lemma exists_eventual_continuous_splitting_frame {X : Type*} [TopologicalSpace X] {H : X → HT → GL n ℂ} {x : X}
    (a : ∀ᶠ y in 𝓝 x, IsWeightAdapted (H y) wt) (c : ∀ᶠ y in 𝓝 x, ContinuousAt H y) :
    ∃ d, ∃ f : X → GL n ℂ, ∀ᶠ y in 𝓝 x, IsHodgeSplitting (H y) wt d (f y) ∧ ContinuousAt f y := by
  obtain ⟨d, g, sp⟩ := a.self_of_nhds.split
  obtain ⟨V, F, v, cf, _, split⟩ := sp.continue a.self_of_nhds
  refine ⟨d, F ∘ H, ?_⟩
  filter_upwards [a, c, c.self_of_nhds (eventually_eventually_nhds.mpr v)] with y hy hc hv
  exact ⟨split _ (mem_of_mem_nhds hv) hy, (cf.continuousAt hv).comp hc⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
