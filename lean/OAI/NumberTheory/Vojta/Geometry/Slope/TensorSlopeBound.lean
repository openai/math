module

public import OAI.NumberTheory.Vojta.Geometry.Slope.MultilinearForms
public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
import OAI.NumberTheory.Vojta.Geometry.Slope.Admissibility

/-!
# Slope inequality by a InvariantTheory certificate and flags

The certificate gives full flags on each factor and monotone weights.
We split each flag triangularly at a place using near-optimal quotient lifts.
Taking the local limit yields a bound on the invariant by a power of the multilinear norm
times a product of powers of norms of the graded lines. Integrating kills
the invariant by the product formula; weighted sums of degrees are controlled
by summation by parts along each flag and the lower bounds on quotient slopes.
-/

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry
namespace Flag

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}

/-- Scalar determinant calculation. -/
lemma deg_scalar (m : AdelicMetric G K) (hm : m.Good) :
    m.deg = - ∫ v, Real.log (m v 1) ∂G.μ := by
  let b := Basis.singleton Unit K
  have h (v) : (m v).det b = m v 1 := by
    rw [(m v).det_eq_prod (G.nonarch v) b]
    · simp [b]
    · intro x i
      exact le_of_eq (by simpa [b] using ((m v).smul x 1).symm)
  simp only [hm.deg_eq b, h]

variable {n : ℕ} (b : Basis (Fin n) K E)

/-- Flag determined by an ordered basis. -/
def cut (j : ℕ) : Submodule K E where
  carrier := {x | ∀ i : Fin n, j ≤ i.val → b.coord i x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' _ _ hx i hi := by rw [map_smul, hx i hi, smul_zero]

lemma cut_n : cut b n = ⊤ :=
  top_unique (fun _ _ i hi => False.elim (not_le_of_gt i.isLt hi))

lemma cut_step (j : ℕ) : cut b j ≤ cut b (j + 1) :=
  fun _ hx i hi => hx i (le_of_lt hi)

/-- Projection onto a graded line. -/
def proj (i : Fin n) : cut b (i.val + 1) →ₗ[K] K :=
  (b.coord i).comp (cut b (i.val + 1)).subtype

lemma proj_surj (i : Fin n) : Function.Surjective (proj b i) := by
  have hb : b i ∈ cut b (i.val + 1) := by
    intro j hj
    simp [(show i < j from hj).ne]
  intro a
  exact ⟨a • ⟨b i, hb⟩, by simp [proj]⟩

lemma proj_exact (i : Fin n) :
    Function.Exact (Submodule.inclusion (cut_step b i.val)) (proj b i) := by
  intro x
  constructor
  · intro h
    have hx : x.1 ∈ cut b i.val := by
      intro j hj
      rcases (show i ≤ j from hj).eq_or_lt with rfl|hj
      · exact h
      · exact x.2 j hj
    exact ⟨⟨x.1, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2 i le_rfl

lemma rank_step [FiniteDimensional K E] (i : Fin n) :
    finrank K (cut b (i.val + 1)) = 1 + finrank K (cut b i.val) := by
  rw [← (proj b i).finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr (proj_surj b i),
    (proj_exact b i).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)]
  simp

variable (m : AdelicMetric G E)

def line (i : Fin n) : AdelicMetric G K :=
  (m.sub (cut b (i.val + 1))).quotient (proj b i) (proj_surj b i)

def cost (i : Fin n) (v : V) : ℝ := Real.log (line b m i v 1)

lemma adapted {v : V} (hm : (m v).Nondegenerate) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin n) K E,
      InvariantTheory.Upper b a ∧ (∀ i, b.repr (a i) i = 1) ∧
      ∀ i, m v (a i) ≤ Real.exp (ε + cost b m i v) := by
  have step (i : Fin n) :
      ∃ x : E, (∀ j, i < j → b.repr x j = 0) ∧ b.repr x i = 1 ∧
        m v x ≤ Real.exp (ε + cost b m i v) := by
    have h : (m.sub (cut b (i.val + 1)) v).Nondegenerate :=
      hm.comp _ (Submodule.injective_subtype _)
    have hpos : 0 < line b m i v 1 :=
      (h.quotient (G.nonarch v) _ (proj_surj b i)).pos one_ne_zero
    obtain ⟨x, hx, hle⟩ := h.exists_lift (G.nonarch v) _ (proj_surj b i) 1 hε
    refine ⟨x, x.2, hx, ?_⟩
    rw [Real.exp_add, cost, Real.exp_log hpos]
    exact hle
  choose x hx diag hle using step
  have hd : b.det x = 1 := by
    have ht : (b.toMatrix x).BlockTriangular id := fun _ _ h => hx _ _ h
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ht]
    simp [Basis.toMatrix_apply, diag]
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (by rw [hd]; exact one_ne_zero))
  refine ⟨Basis.mk li sp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hx, diag, hle⟩

/-- Summation by parts. -/
lemma weight_bound (d : ℕ → ℝ) (hd : ∀ j, d j ≤ d n)
    (w : Fin n → ℝ) (hw : Monotone w) (a : ℝ) (ha : ∀ i, a ≤ w i) :
    ∑ i, w i * (d i.val - d (i.val + 1)) ≤ a * (d 0 - d n) := by
  induction n generalizing d a with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ w 0 * (d 0 - d 1) + w 0 * (d 1 - d (n + 1)) :=
        add_le_add le_rfl <| ih (fun j => d (j + 1)) (fun _ => hd _) (fun i => w i.succ)
          (fun _ _ h => hw (Fin.succ_le_succ_iff.mpr h)) _ (fun _ => hw (Fin.zero_le _))
      _ = w 0 * (d 0 - d (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonpos_right (ha 0) (sub_nonpos.mpr (hd 0))

variable [FiniteDimensional K E]

lemma good_line (hm : m.Good) (i : Fin n) : (line b m i).Good :=
  (hm.sub _).quotient _ _

lemma integrable (hm : m.Good) (i : Fin n) :
    Integrable (cost b m i) G.μ :=
  (good_line b m hm i).integrable _

lemma degree_step (hm : m.Good) (i : Fin n) :
    (m.sub (cut b (i.val + 1))).deg =
      (m.sub (cut b i.val)).deg - ∫ v, cost b m i v ∂G.μ := by
  change _ = _ - ∫ v, Real.log (line b m i v 1) ∂G.μ
  rw [sub_eq_add_neg, ← deg_scalar _ (good_line b m hm i)]
  exact (hm.sub _).deg_exact _ _ (Submodule.inclusion_injective _) _ (proj_exact b i)

lemma weight_le (hm : m.Good) {r : ℝ} (hr : m.MinGE r)
    (w : Fin n → ℕ) (hw : Monotone w) :
    ∑ i, (w i : ℝ) * (∫ v, cost b m i v ∂G.μ) ≤ - ↑(∑ i, w i) * r := by
  let D (S : Submodule K E) := (m.sub S).deg - finrank K S * r
  let d j := D (cut b j)
  have hd j : d j ≤ d n := by
    unfold d
    rw [cut_n]
    unfold D
    rw [hm.deg_sub_top, finrank_top]
    linarith only [hr (cut b j)]
  rw [Nat.cast_sum, neg_mul, ← zero_sub, le_sub_iff_add_le, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have we := weight_bound d hd (fun i => (w i : ℝ)) (fun _ _ h => Nat.cast_le.mpr (hw h))
    0 (fun _ => Nat.cast_nonneg _)
  rw [zero_mul] at we
  refine le_trans (le_of_eq ?_) we
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold d D
  rw [rank_step, degree_step b m hm, Nat.cast_add, Nat.cast_one]
  ring

end Flag

open Filter Topology

/-- The pointwise (local) estimate for the invariant. -/
lemma local_estimate
    {K : Type} [Field K] {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
    {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {n : ι → ℕ} {t : MultilinearMap K E K}
    (c : InvariantTheory.Certificate n t) (m : ∀ i, AdelicMetric G (E i))
    (v : V) (g : ℝ)
    (hm : ∀ i, (m i v).Nondegenerate)
    (hg : ∀ x, G.abs v (t x) ≤ Real.exp g * ∏ i, m i v (x i)) :
    Real.log (G.abs v c.q) ≤
      c.m * g + ∑ i, ∑ j, c.w i j * Flag.cost (c.basis i) (m i) j v := by
  let f i j := Flag.cost (c.basis i) (m i) j v
  let R (ε : ℝ) := c.m * g + ∑ i, ∑ j, c.w i j * (ε + f i j)
  have hR : Continuous R := by unfold R; fun_prop
  suffices Real.log (G.abs v c.q) ≤ R 0 by simpa [R, f]
  apply ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hR.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  choose a upper diag hle using fun i =>
    Flag.adapted (c.basis i) (m i) (hm i) (show 0 < ε from hε)
  apply (Real.log_le_iff_le_exp ((G.abs v).pos c.q_ne)).mpr
  have h := c.le (G.abs v) (G.nonarch v) a upper
    (fun i j => Real.exp (ε + f i j)) (Real.exp g)
    (fun j => (hg _).trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => (m _ v).nonneg _) (fun _ _ => hle _ _))
      (Real.exp_pos _).le))
  unfold R
  rw [Real.exp_add]
  simpa [diag, Real.exp_sum, Real.exp_nat_mul] using h

public theorem slopeInequality (git : InvariantTheory.TensorPrinciple) : SlopeInequality := by
  intro K _ _ V _ G ι _ E _ _ _ m hm r hr t ht g hg h
  obtain ⟨c⟩ := git.exists_cert (fun i => finrank K (E i)) (fun _ => rfl) ht
  let f i j v := c.w i j * Flag.cost (c.basis i) (m i) j v
  have hf i j : Integrable (f i j) G.μ := (Flag.integrable _ _ (hm i) j).const_mul _
  let F i v := ∑ j, f i j v
  have hF i : Integrable (F i) G.μ := integrable_finsetSum _ (fun j _ => hf i j)
  have hle i : (∫ v, F i v ∂G.μ) ≤ -(c.m : ℝ) * r i := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => hf i j)]
    simpa only [f, integral_const_mul, c.w_sum] using
      Flag.weight_le (c.basis i) _ (hm i) (hr i) _ (c.w_mono i)
  have hs : Integrable (fun v => ∑ i, F i v) G.μ := integrable_finsetSum _ (fun i _ => hF i)
  have key : 0 ≤ c.m * (∫ v, g v ∂G.μ) + ∑ i, ∫ v, F i v ∂G.μ := by
    rw [← G.prod_eq c.q, ← integral_const_mul, ← integral_finsetSum _ (fun i _ => hF i),
      ← integral_add (hg.const_mul _) hs]
    refine integral_mono_ae (G.integrable _) ((hg.const_mul _).add hs) ?_
    filter_upwards [ae_all_iff.mpr (fun i => (hm i).ae_nd), h] with v hm hg
    exact local_estimate c m v (g v) hm hg
  apply le_of_mul_le_mul_left _ (show 0 < (c.m : ℝ) by exact_mod_cast c.m_pos)
  rw [← sub_nonneg, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  exact key.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hle i)))

end OAI.NumberTheory.Vojta.Geometry
