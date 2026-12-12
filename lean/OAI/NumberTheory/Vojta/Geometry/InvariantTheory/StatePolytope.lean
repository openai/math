module

public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCoordinates
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology

/-!
# Rational nearest point on a state polytope

A nonempty finite family of rational vectors has a rational convex combination
closest to zero. We first use the ordinary Euclidean projection theorem and
then transfer complementary slackness to ℚ. This gives a weight optimization
lemma for tensors in fixed coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.InvariantTheory

open Module Filter Topology
open scoped RealInnerProductSpace

public theorem positive_retraction {I : Type} [Finite I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ i, 0 ≤ f (x i) := by
  let b := Free.chooseBasis ℚ ℝ
  choose s hs using fun j =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b j)
  let f (n : ℕ) : ℝ →ₗ[ℚ] ℚ := b.constr ℚ fun j => s j n
  have lim (y : ℝ) : Tendsto (fun n => (f n y : ℝ)) atTop (𝓝 y) := by
    nth_rw 2 [← b.linearCombination_repr y]
    simp only [f, Basis.constr_apply, Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum,
      smul_eq_mul, Rat.cast_mul, Rat.smul_def]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hs j).2.2
  have pos (y : ℝ) (hy : 0 < y) : ∀ᶠ n in atTop, 0 < f n y := by
    simpa using (lim y).eventually (lt_mem_nhds hy)
  have nn : ∀ᶠ n in atTop, ∀ i, 0 ≤ f n (x i) := by
    rw [eventually_all]
    intro i
    rcases (hx i).eq_or_lt with h|h
    · simp [← h]
    exact (pos _ h).mono fun _ h' => h'.le
  obtain ⟨n, hn, h⟩ := ((pos 1 one_pos).and nn).exists
  exact ⟨(f n 1)⁻¹ • f n, inv_mul_cancel₀ hn.ne', fun i =>
    mul_nonneg (inv_nonneg.mpr hn.le) (h i)⟩

section

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

lemma nearest_real (v : I → J → ℝ) :
    ∃ y : J → ℝ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  classical
  let u (i : I) : EuclideanSpace ℝ J := WithLp.toLp 2 (v i)
  have sub := subset_convexHull ℝ (Set.range u)
  have conv := convex_convexHull ℝ (Set.range u)
  obtain ⟨x, hx, h⟩ := exists_norm_eq_iInf_of_complete_convex
    ((Set.range_nonempty u).mono sub)
    ((Set.finite_range u).isCompact_convexHull ℝ).isComplete conv 0
  refine ⟨x.ofLp, fun i => ?_, ?_⟩
  · have hi := (norm_eq_iInf_iff_real_inner_le_zero conv hx).mp h (u i) (sub ⟨i, rfl⟩)
    rw [zero_sub, inner_neg_left, neg_nonpos, inner_sub_right, sub_nonneg,
      ← real_inner_comm x (u i)] at hi
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    exact hi
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, nn, total, e⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total] at e
  refine ⟨fun i => if i ∈ s then w i else 0,
    fun i => by by_cases hi : i ∈ s <;> simp [hi, nn], ?_, ?_⟩
  · simp [total]
  · rw [← e]
    simp [ite_smul, u]

/-- Nearest point in a rational convex hull. -/
public theorem nearest_rat (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = y := by
  let u (i : I) (j : J) : ℝ := v i j
  obtain ⟨x, hx, w, nn, total, e⟩ := nearest_real u
  obtain ⟨f, f1, pos⟩ := positive_retraction
    (Sum.elim w (fun i => x ⬝ᵥ u i - x ⬝ᵥ x))
    (fun i => by cases i with | inl i => exact nn i | inr i => exact sub_nonneg.mpr (hx i))
  have mul (a : ℝ) (q : ℚ) : f (a * q) = f a * q := by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  let y := f ∘ x
  have ftotal : ∑ i, f (w i) = 1 := by rw [← map_sum, total, f1]
  have fy : ∑ i, f (w i) • v i = y := by
    funext j
    simp [y, ← e, u, mul, Finset.sum_apply]
  refine ⟨y, ?_, f ∘ w, fun i => pos (.inl i), ftotal, fy⟩
  have dot (i : I) : y ⬝ᵥ v i = f (x ⬝ᵥ u i) := by simp [y, u, dotProduct, mul]
  -- Complementary slackness: for each i with nonzero weight, the bound is tight.
  have hxs : ∑ i, w i * (x ⬝ᵥ x) = ∑ i, w i * (x ⬝ᵥ u i) := by
    rw [← Finset.sum_mul, total, one_mul]
    simpa [dotProduct_sum, dotProduct_smul] using congrArg (x ⬝ᵥ ·) e.symm
  have each := (Finset.sum_eq_sum_iff_of_le
    (fun i _ => mul_le_mul_of_nonneg_left (hx i) (nn i))).mp hxs
  have yy : y ⬝ᵥ y = f (x ⬝ᵥ x) := calc
    _ = ∑ i, f (w i) * (y ⬝ᵥ v i) := by
      simpa [dotProduct_sum, dotProduct_smul] using congrArg (y ⬝ᵥ ·) fy.symm
    _ = ∑ i, f (w i) * f (x ⬝ᵥ x) := Finset.sum_congr rfl fun i hi => by
      by_cases wi : w i = 0
      · simp [wi]
      rw [dot, mul_left_cancel₀ wi (each i hi)]
    _ = _ := by rw [← Finset.sum_mul, ftotal, one_mul]
  intro i
  rw [yy, dot, ← sub_nonneg, ← map_sub]
  exact pos (.inr i)

end

@[expose] public section

-- Cf. Transcendence.rat_vec_multiple; here avoid unrelated imports.
lemma integer_multiple {I : Type} [Fintype I] (x : I → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℤ, ∀ i, (c i : ℚ) = m * x i := by
  classical
  let d i := (x i).den
  refine ⟨∏ i, d i, Finset.prod_pos (fun _ _ => Rat.den_pos _),
    (fun i => ((Finset.univ.erase i).prod d : ℕ) * (x i).num), fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num,
    ← Finset.prod_erase_mul _ d (Finset.mem_univ i), Nat.cast_mul, mul_assoc]

lemma natural_multiple {I : Type} [Fintype I] {x : I → ℚ} (hx : ∀ i, 0 ≤ x i) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : I → ℕ, ∀ i, (c i : ℚ) = m * x i := by
  obtain ⟨m, hm, c, e⟩ := integer_multiple x
  refine ⟨m, hm, fun i => (c i).toNat, fun i => ?_⟩
  have nn : 0 ≤ (c i : ℚ) := (e i).symm ▸ mul_nonneg (by positivity) (hx i)
  rw [← e i]
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ c i by exact_mod_cast nn)

lemma nearest_uniform {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    (v : I → J → ℚ) :
    ∃ y : J → ℚ, (∀ i, y ⬝ᵥ y ≤ y ⬝ᵥ v i) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ a : Fin m → I, ∑ l, v (a l) = (m : ℚ) • y := by
  obtain ⟨y, hy, w, nn, total, e⟩ := nearest_rat v
  obtain ⟨m, hm, c, hc⟩ := natural_multiple nn
  have h : ∑ i, (c i : ℚ) = m := by simp [hc, ← Finset.mul_sum, total]
  have hm' : ∑ i, c i = m := by exact_mod_cast h
  let f : (Σ i, Fin (c i)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hm'])
  refine ⟨y, hy, m, hm, fun l => (f.symm l).fst, ?_⟩
  rw [← f.sum_comp, Fintype.sum_sigma, ← e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← hc i, Nat.cast_smul_eq_nsmul]
  simp

/-! ## Scaling weights -/

variable {ι : Type} {n : ι → ℕ}

/-- Integer multiplicities realizing a rational weight. -/
structure Scale (w : Weight n) (m : ℕ) (c : Cell n → ℕ) : Prop where
  pos : 0 < m
  cast : ∀ a, (c a : ℚ) = m * w a

namespace Scale

variable {w : Weight n} {m : ℕ} {c : Cell n → ℕ} (h : Scale w m c)
include h

lemma le_iff {a b} : c a ≤ c b ↔ w a ≤ w b := by
  rw [← Nat.cast_le (α := ℚ), h.cast, h.cast,
    mul_le_mul_iff_right₀ (by exact_mod_cast h.pos)]

lemma eq_iff {a b} : c a = c b ↔ w a = w b := by
  rw [le_antisymm_iff, h.le_iff, h.le_iff, ← le_antisymm_iff]

lemma increasing (hw : Increasing w) : Increasing c :=
  fun i _ _ h' => h.le_iff.mpr (hw i h')

lemma mul_swap {m' : ℕ} {c' : Cell n → ℕ} (h' : Scale w m' c') (a : Cell n) :
    m' * c a = m * c' a := by
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, Nat.cast_mul, h.cast, h'.cast,
    mul_left_comm]

lemma levi_to_weight {R : Type} [CommRing R] {g : GLs n R}
    (hg : g ∈ Levi R c) : g ∈ Levi R w :=
  fun i => mem_levi.mpr fun _ _ ne => mem_levi.mp (hg i) (h.eq_iff.not.mpr ne)

end Scale

/-! ## Best weight in fixed coordinates -/

/-- Rational convex hull membership, with integer multiplicities. -/
def Centered (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∃ m, ∃ a : Word n m, (∀ l, a l ∈ s) ∧ Scale w m (counts a)

variable [Fintype ι]

/-- Objective function (squared norm). -/
def score (w : Weight n) : ℚ := w ⬝ᵥ w

lemma score_perm (w : Weight n) (p : Perms n) :
    score (w ∘ permCell p) = score w :=
  Equiv.sum_comp (permCell p) fun a => w a * w a

/-- The hyperplane normal to `w` through `w` separates the origin
from the marks of `s`. -/
def Feasible (s : Set (Tup n)) (w : Weight n) : Prop :=
  ∀ j ∈ s, score w ≤ wt w j

variable {s : Set (Tup n)} {v w : Weight n}

lemma best_weight (hs : s.Nonempty) : ∃ w, Feasible s w ∧ Centered s w := by
  classical
  have : Nonempty s := hs.to_subtype
  obtain ⟨w, hw, m, hm, a, ha⟩ := nearest_uniform fun j : s => mark j.val
  let b : Word n m := fun l => a l
  exact ⟨w, fun j hj => (hw ⟨j, hj⟩).trans_eq (dotProduct_mark w j),
    m, b, fun l => (a l).prop, hm, congrFun ((counts_cast b).trans ha)⟩

lemma Feasible.le_dotProduct (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ v ⬝ᵥ w := by
  obtain ⟨m, a, ha, h⟩ := hw
  have he : ∑ l, mark (a l) = (m : ℚ) • w :=
    (counts_cast a).symm.trans (funext h.cast)
  have := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hv (a l) (ha l))
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℚ) by exact_mod_cast h.pos)
  simpa [← dotProduct_mark, ← dotProduct_sum, he, dotProduct_smul] using this

lemma Feasible.eq_centered (hv : Feasible s v) (hw : Centered s w)
    (h : score w ≤ score v) : v = w := by
  have h' := hv.le_dotProduct hw
  unfold score at h h'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w v]
  linarith

lemma Feasible.le_centered (hv : Feasible s v) (hw : Centered s w) :
    score v ≤ score w := by
  by_contra! hn
  exact hn.ne' (congrArg score (hv.eq_centered hw hn.le))

lemma Feasible.centered (hw : Feasible s w) (hs : s.Nonempty)
    (h : ∀ v, Feasible s v → score v ≤ score w) : Centered s w := by
  obtain ⟨v, hv, hc⟩ := best_weight hs
  exact (hw.eq_centered hc (h v hv)).symm ▸ hc

lemma exists_max_feasible (S : Set (Set (Tup n))) (hS : S.Nonempty)
    (hne : ∀ s ∈ S, Set.Nonempty s) :
    ∃ s ∈ S, ∃ w, Feasible s w ∧
      ∀ t ∈ S, ∀ v, Feasible t v → score v ≤ score w := by
  have : Nonempty S := hS.to_subtype
  choose b f c using fun s : S => best_weight (hne s.val s.prop)
  obtain ⟨s, hs⟩ := Finite.exists_max (fun s => score (b s))
  exact ⟨s, s.prop, b s, f s, fun t ht _ h => (h.le_centered (c ⟨t, ht⟩)).trans (hs _)⟩

/-! ## Tensors -/

variable {R S : Type} [CommRing R] [CommRing S] {x : Tup n → R}

open Function (support)

lemma Feasible.comp (h : Feasible (support x) w) (f : R →+* S) :
    Feasible (support (f ∘ x)) w :=
  fun j hj => h j (fun h0 => hj ((congrArg f h0).trans (map_zero f)))

lemma Feasible.of_comp (f : R →+* S) (hf : Function.Injective f)
    (h : Feasible (support (f ∘ x)) w) : Feasible (support x) w :=
  fun j hj => h j (fun h0 => hj (hf (h0.trans (map_zero f).symm)))

variable [DecidableEq ι]

lemma Feasible.act_Par (h : Feasible (support x) w)
    {g : GLs n R} (hg : g ∈ Par R w) :
    Feasible (support (act x g)) w :=
  lower_act_Par hg h

lemma Feasible.permute (h : Feasible (support x) w) (p : Perms n) :
    Feasible (support (act x (permG R p))) (w ∘ permCell p) := by
  intro j hj
  rw [score_perm, wt_perm]
  apply h
  change x _ ≠ 0
  rwa [← act_permG x]

end
end OAI.NumberTheory.Vojta.Geometry.InvariantTheory
