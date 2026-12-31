module

public import Mathlib.Topology.MetricSpace.Ultra.Basic

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Multiset.Interval
import OAI.LinearAlgebra.Langlands.MaxBasis
import OAI.LinearAlgebra.Langlands.Saturate

/-!
# Bases stable under Weil and monodromy operators
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open LinearAlgebra.Langlands

open Module Polynomial

variable {K V ι : Type} [NormedField K] [IsUltrametricDist K]
  [AddCommGroup V] [Module K V] [Fintype ι]

def Stable (b : Basis ι K V) (T : End K V) : Prop :=
  ∀ i j, ‖b.coord i (T (b j))‖ ≤ 1

lemma stable_pair [IsAlgClosed K] [FiniteDimensional K V]
    (b : Basis ι K V) (F N : End K V) (hn : IsNilpotent N)
    (hf : ∀ x ∈ F.charpoly.roots, ‖x‖ ≤ 1)
    (q : K) (hq : ‖q‖ ≤ 1) (h : ∀ x, F (N x) = q • N (F x)) :
    ∃ c : Basis ι K V, Stable c F ∧ Stable c N := by
  classical
  obtain ⟨n, hn⟩ := hn
  let r := F.charpoly.roots
  let P (s : Multiset K) := (s.map (fun x => X - C x)).prod
  have hz : aeval F (P r) = 0 := by
    rw [show P r = F.charpoly from
        ((IsAlgClosed.splits _).eq_prod_roots_of_monic F.charpoly_monic).symm]
    exact F.aeval_self_charpoly
  let v (j : ℕ) s i := (N ^ j) ((aeval F (P s)) (b i))
  let L := Fin (n+1) × Set.Iic r × ι
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  let w (x : L) := v x.1 x.2.1 x.2.2
  have hw : Submodule.span K (Set.range w) = ⊤ := by
    rw [eq_top_iff, ← b.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨(0, ⟨0, Multiset.zero_le _⟩, i), by simp [w, v, P]⟩
  obtain ⟨c, a, ha, hc⟩ := exists_basis_coord_norm_le_one b w hw
    (fun _ => continuous_of_discreteTopology)
  have hv (j) (hj : j ≤ n) (s) (hs : s ≤ r) (i t) : ‖c.coord t (v j s i)‖ ≤ 1 :=
    hc (⟨j, by omega⟩, ⟨s, hs⟩, i) t
  have next (s) (hs : s < r) : ∃ x, x ::ₘ s ≤ r := by
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hs.le
    cases u using Multiset.induction_on with
    | empty => simp at hu; exact (hs.ne hu.symm).elim
    | @cons x u => exact ⟨x, Multiset.le_iff_exists_add.mpr ⟨u, by simpa using hu⟩⟩
  have qcomm (j : ℕ) (x) : F ((N ^ j) x) = q ^ j • (N ^ j) (F x) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', End.mul_apply, h, ih, map_smul, smul_smul, pow_succ']; rfl
  refine ⟨c, fun t l => ?_, fun t l => ?_⟩
  all_goals
    rw [← ha]
    generalize a l = y
    obtain ⟨⟨j, hj⟩, ⟨s, hs⟩, i⟩ := y
    change s ≤ r at hs
  · change ‖c.coord t (F (v j s i))‖ ≤ 1
    rcases hs.eq_or_lt with rfl | hs'
    · simp [v, hz]
    obtain ⟨x, hx⟩ := next s hs'
    have hxn := hf x (Multiset.mem_of_le hx (Multiset.mem_cons_self ..))
    have e : F (v j s i) = q ^ j • (v j (x ::ₘ s) i + x • v j s i) := by
      unfold v
      rw [qcomm, show P (x ::ₘ s) = (X - C x) * P s by simp [P],
        map_mul, map_sub, aeval_X, aeval_C,
        End.mul_apply, LinearMap.sub_apply, show ∀ y, algebraMap K (End K V) x y = x • y from fun y => rfl, map_sub,
        map_smul, sub_add_cancel]
    rw [e, map_smul, map_add, map_smul, smul_eq_mul, norm_mul, norm_pow]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)).trans
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv _ (by omega) _ hx ..) ?_)
    rw [smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hxn).trans (hv _ (by omega) _ hs ..)
  · change ‖c.coord t (N (v j s i))‖ ≤ 1
    by_cases hj' : j = n
    · simp [v, hj', hn]
    simpa only [v, pow_succ', End.mul_apply] using hv (j+1) (by omega) _ hs i t

lemma stable_iff (b : Basis ι K V) (T : End K V) :
    Stable b T ↔ ∀ x, ‖b.equivFun (T x)‖ ≤ ‖b.equivFun x‖ := by
  classical
  constructor
  · intro h x
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => ?_)
    change ‖b.coord i (T x)‖ ≤ _
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun j _ => ?_)
    rw [map_smul, map_smul, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h i j)).trans
      (norm_le_pi_norm (b.equivFun x) j)
  · intro h i j
    have hj : b.equivFun (b j) = Pi.single j 1 := by
      ext; simp [Pi.single_apply, eq_comm]
    exact (norm_le_pi_norm (b.equivFun (T (b j))) i).trans
      ((h (b j)).trans_eq (by rw [hj, Pi.norm_single, norm_one]))

/-- A basis adapted to a subspace. -/
def Adapted (b : Basis ι K V) (W : Submodule K V) (s : Finset ι) : Prop :=
  ∀ x, x ∈ W ↔ ∀ i ∉ s, b.coord i x = 0

private lemma adapt_one (b : Basis ι K V) (W : Submodule K V) :
    ∃ (c : Basis ι K V) (s : Finset ι), Adapted c W s ∧
      (∀ T, Stable b T → Stable c T) ∧
      (∀ (U : Submodule K V) (t : Finset ι), W ≤ U → Adapted b U t → Adapted c U t) := by
  classical
  obtain ⟨s, e, _, hn, he, hu⟩ :=
    exists_isometric_coordinates (W.map b.equivFun.toLinearMap)
  let c := Basis.ofEquivFun (b.equivFun.trans e)
  have hc (x) : c.equivFun x = e (b.equivFun x) := by
    rw [Basis.equivFun_ofEquivFun]; rfl
  refine ⟨c, s.toFinset, ?_, ?_, ?_⟩
  · intro x
    change x ∈ W ↔ ∀ i ∉ s.toFinset, c.equivFun x i = 0
    simp only [Set.mem_toFinset, hc]
    rw [← he, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  · intro T h
    rw [stable_iff] at *
    exact fun x => by rw [hc, hc, hn, hn]; exact h x
  · intro U t hle ht x
    rw [ht x]
    refine forall_congr' (fun i => forall_congr' (fun hi => ?_))
    change _ ↔ c.equivFun x i = 0
    rw [hc, hu]
    · rfl
    · rintro y ⟨v, hv, rfl⟩
      exact (ht v).mp (hle hv) i hi

lemma adapt_two (b : Basis ι K V) {W U : Submodule K V} (h : W ≤ U) :
    ∃ (c : Basis ι K V) (s t : Finset ι), Adapted c W s ∧ Adapted c U t ∧
      ∀ T, Stable b T → Stable c T := by
  obtain ⟨d, t, ht, hd, -⟩ := adapt_one b U
  obtain ⟨c, s, hs, hc, he⟩ := adapt_one d W
  exact ⟨_, _, _, hs, he _ _ h ht, fun T => (hc T).comp (hd T)⟩

omit [IsUltrametricDist K]
variable {b : Basis ι K V} {W U : Submodule K V} {s t : Finset ι}

omit [Fintype ι] in
lemma Adapted.mem (h : Adapted b W s) (i) : b i ∈ W ↔ i ∈ s := by
  classical
  rw [h]
  refine ⟨fun he => by_contra (fun hn => ?_), fun hi j hj => ?_⟩
  · simpa using he i hn
  · have : i ≠ j := ne_of_mem_of_not_mem hi hj
    simp [this]

omit [Fintype ι] in
lemma Adapted.subset (h : Adapted b W s) (h' : Adapted b U t) (hle : W ≤ U) : s ⊆ t :=
  fun i hi => (h'.mem i).mp (hle ((h.mem i).mpr hi))

lemma Adapted.span (h : Adapted b W s) :
    Submodule.span K (Set.range (fun i : s => b i)) = W := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact (h.mem _).mpr i.2
  · intro x hx
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [show b.repr x i = 0 from (h x).mp hx i hi, zero_smul]
      exact zero_mem _

lemma Adapted.finrank (h : Adapted b W s) : Module.finrank K W = s.card := by
  have hl : LinearIndependent K (fun i : s => b i) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [← h.span, finrank_span_eq_card hl, Fintype.card_coe]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
