module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Mesh
public import OAI.NumberTheory.Transcendence.VolumeComparison.OperatorNorm
public import Mathlib.Topology.Instances.Matrix

/-!
# Coefficient bounds with slopes

Matrix operator norms, at all embeddings. Following *p-adic Schanuel* §8,
especially the allowance for convolution.

* `Pole` support
* `Guard` ("eq:comparison-coeff", norm part)
* `Bulk` strengthened form: at infinity sum all the weighted norms,
  rather than bounding each individually. Convolves with no loss.
  Passing from Guard to Bulk realizes precisely the slope-increase
  and geometric mesh cost of lines 5547ff. Arbitrary mixed products
  can thus be dealt with by a single slope increase.
  See `Windfall` for the convolution result.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open Arith Real
open scoped Kronecker

variable {J K X Y Z W : Type} [Field K]

def Pole (m : J → ℤ) (M : Matrix X Y (Puiseux J K)) : Prop :=
  ∀ i, coeffM M i ≠ 0 → 0 ≤ i + m

theorem pole_iff {m : J → ℤ} {M : Matrix X Y (Puiseux J K)} :
    Pole m M ↔ ∀ x y i, i ∈ (M x y).support → 0 ≤ i + m := by
  simp only [Pole, Ne, ← Matrix.ext_iff, coeffM_apply, Matrix.zero_apply, not_forall,
    exists_imp, HahnSeries.mem_support]
  exact ⟨fun h x y i => h i x y, fun h i x y => h x y i⟩

theorem Pole.mono {m m' : J → ℤ} {M : Matrix X Y (Puiseux J K)} (hp : Pole m M)
    (h : m ≤ m') : Pole m' M :=
  fun i hi => (hp i hi).trans (by gcongr)

open HahnSeries

theorem pole_C (A : Matrix X Y K) : Pole (J := J) 0 (A.map C) := by
  classical
  intro i h
  by_cases hi : i = 0
  · simp [hi]
  · simp [coeffM_C,hi] at h

theorem Pole.add {m : J → ℤ} {M N : Matrix X Y (Puiseux J K)}
    (hp : Pole m M) (hq : Pole m N) : Pole m (M + N) := by
  rw [pole_iff] at *
  exact fun _ _ _ hi => (support_add_subset _ _ hi).elim (hp _ _ _) (hq _ _ _)

private theorem pole_mul_aux {m n : J → ℤ} {f g : Puiseux J K}
    (hf : ∀ i ∈ f.support, 0 ≤ i + m) (hg : ∀ i ∈ g.support, 0 ≤ i + n)
    {i} (hi : i ∈ (f*g).support) : 0 ≤ i + (m+n) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := support_mul_subset hi
  rw [add_add_add_comm]
  exact add_nonneg (hf _ ha) (hg _ hb)

theorem Pole.mul [Fintype Y] {m n : J → ℤ} {M : Matrix X Y (Puiseux J K)}
    {N : Matrix Y Z (Puiseux J K)} (hp : Pole m M) (hq : Pole n N) :
    Pole (m+n) (M*N) := by
  rw [pole_iff] at *
  intro x z i hi
  rw [mem_support, Matrix.mul_apply, coeff_sum] at hi
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact pole_mul_aux (hp x y) (hq y z) hy

theorem Pole.kron {m n : J → ℤ} {M : Matrix X Y (Puiseux J K)}
    {N : Matrix Z W (Puiseux J K)} (hp : Pole m M) (hq : Pole n N) :
    Pole (m+n) (M ⊗ₖ N) := by
  rw [pole_iff] at *
  exact fun x y _ => pole_mul_aux (hp x.1 y.1) (hq x.2 y.2)

variable [Fintype J] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
variable (e : J → ℕ+) (m : J → ℤ) (v : Option Nat.Primes)
    (σ : K →+* completedAt v) (b : ℝ) (h : J → ℝ)
    (M : Matrix X Y (Puiseux J K))

def Guard : Prop :=
  ∀ i, opNorm v ((coeffM M i).map σ) ≤ exp (b + depth e h (i + m))

def fiberCost (i : J → ℤ) : ℝ :=
  opNorm v ((coeffM M i).map σ) * exp (-depth e h (i + m))

/-- At infinity, weighted ℓ¹ bound. -/
structure Bulk : Prop where
  single : ∀ i, fiberCost e m v σ h M i ≤ exp b
  range : v = none → ∀ s : Finset (J → ℤ), ∑ i ∈ s, fiberCost e m v σ h M i ≤ exp b

theorem fiberCost_le_iff (i) :
    fiberCost e m v σ h M i ≤ exp b ↔
    opNorm v ((coeffM M i).map σ) ≤ exp (b + depth e h (i + m)) := by
  rw [fiberCost, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), exp_add]

theorem fiberCost_nonneg (i) : 0 ≤ fiberCost e m v σ h M i :=
  mul_nonneg (opNorm_nonneg ..) (exp_pos _).le

variable {e m v σ b h M}

theorem Bulk.guard (hb : Bulk e m v σ b h M) : Guard e m v σ b h M :=
  fun i => (fiberCost_le_iff ..).mp (hb.single i)

theorem Bulk.of_range (hr : ∀ s : Finset (J → ℤ),
    ∑ i ∈ s, fiberCost e m v σ h M i ≤ exp b) :
    Bulk e m v σ b h M :=
  ⟨fun i => by simpa using hr {i}, fun _ => hr⟩

theorem Guard.bulk_nonarch (hb : Guard e m v σ b h M) (hv : v ≠ none) :
    Bulk e m v σ b h M :=
  ⟨fun i => (fiberCost_le_iff ..).mpr (hb i), fun h => (hv h).elim⟩

theorem Guard.bulk (hb : Guard e m v σ b h M) (hp : Pole m M)
    {d : J → ℝ} (hd : ∀ j, 0 < d j) :
    Bulk e m v σ (b + geo e d) (h+d) M := by
  refine Bulk.of_range fun s => sum_le_geo e hd m s (fun i hpos => ?_)
  refine ⟨hp i ?_, (fiberCost_le_iff ..).mpr ((hb i).trans ?_)⟩
  · intro hc
    simp [fiberCost, hc] at hpos
  · rw [depth_add_left]
    exact exp_le_exp.mpr (by linarith)

theorem Bulk.mono_cost (hb : Bulk e m v σ b h M) {m' b' h'} {M' : Matrix Z W (Puiseux J K)}
    (hb' : b ≤ b')
    (hc : ∀ i, fiberCost e m' v σ h' M' i ≤ fiberCost e m v σ h M i) :
    Bulk e m' v σ b' h' M' where
  single i := (hc i).trans ((hb.single i).trans (exp_le_exp.mpr hb'))
  range hv s := (Finset.sum_le_sum (fun i _ => hc i)).trans
    ((hb.range hv s).trans (exp_le_exp.mpr hb'))

theorem Bulk.mono (hb : Bulk e m v σ b h M) (hp : Pole m M)
    {m' b' h'} (hm : m ≤ m') (hb' : b ≤ b') (hh : h ≤ h') (hh' : 0 ≤ h') :
    Bulk e m' v σ b' h' M := by
  refine hb.mono_cost hb' fun i => ?_
  by_cases hi : coeffM M i = 0
  · simp [fiberCost, hi]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    ((depth_mono_left e hh (hp i hi)).trans (depth_mono_right e hh' (by gcongr)))))
    (opNorm_nonneg ..)

theorem bulk_C {A : Matrix X Y K} (hc : opNorm v (A.map σ) ≤ exp b) :
    Bulk e 0 v σ b h (A.map C) := by
  classical
  refine Bulk.of_range fun s => ?_
  have z (i) (hi : i ≠ 0) : fiberCost e 0 v σ h (A.map C) i = 0 := by
    simp [fiberCost, coeffM_C, hi]
  by_cases hs : 0 ∈ s
  · rw [Finset.sum_eq_single_of_mem 0 hs (fun i _ => z i)]
    simpa [fiberCost, coeffM_C]
  · rw [Finset.sum_eq_zero (fun i hi => z i (fun he => hs (he ▸ hi)))]
    exact (exp_pos _).le

variable {ι : Type*}

omit [Fintype X] [Fintype Y] [Fintype J] in
theorem coeffM_sum (s : Finset ι) (A : ι → Matrix X Y (Puiseux J K)) (i) :
    coeffM (∑ a ∈ s, A a) i = ∑ a ∈ s, coeffM (A a) i := by
  ext
  simp [Matrix.sum_apply, coeff_sum]

omit [Fintype X] [Fintype Y] [Fintype J] in
theorem pole_sum {s : Finset ι} {A : ι → Matrix X Y (Puiseux J K)}
    (hp : ∀ a ∈ s, Pole m (A a)) : Pole m (∑ a ∈ s, A a) := by
  intro i hi
  rw [coeffM_sum] at hi
  obtain ⟨a,ha,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact hp a ha i hi

theorem ultra_sum_op (hv : v ≠ none) {s : Finset ι} {A : ι → Matrix X Y (completedAt v)}
    {c : ℝ} (hc : 0 ≤ c) (ha : ∀ a ∈ s, opNorm v (A a) ≤ c) :
    opNorm v (∑ a ∈ s, A a) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simpa
  exact ((ultra_opNorm v hv).apply_sum_le_sup hne).trans (Finset.sup'_le _ _ ha)

open Filter

/-- At root arguments of these depths; shrinkage (including to zero)
allowed in variables with no pole. -/
structure Inside (e : J → ℕ+) (m : J → ℤ) (r : J → ℝ)
    {F : Type*} [NormedField F] (z : J → F) : Prop where
  le_rad : ∀ j, ‖z j‖ ≤ rad e r j
  eq_rad : ∀ j, 0 < m j → ‖z j‖ = rad e r j

def termM (v : Option Nat.Primes) (σ : K →+* completedAt v) (z : J → completedAt v)
    (M : Matrix X Y (Puiseux J K)) (i : J → ℤ) : Matrix X Y (completedAt v) :=
  mon z i • (coeffM M i).map σ

variable {r : J → ℝ} {z : J → completedAt v}

omit [Fintype X] [Fintype Y] in
theorem termM_apply (i x y) :
    termM v σ z M i x y = term σ z (M x y) i := mul_comm _ _

theorem Guard.term_le (hb : Guard e m v σ b h M) (hp : Pole m M) (hi : Inside e m r z) (i) :
    opNorm v (termM v σ z M i) ≤ exp ((b + depth e r m) - depth e (r-h) (i+m)) := by
  by_cases hM : coeffM M i = 0
  · simp [termM, hM, (exp_pos _).le]
  rw [termM, opNorm_smul]
  refine (mul_le_mul (norm_mon_le e (i := i) hi.le_rad (fun j hj =>
    hi.eq_rad j (by have := hp i hM j; simp at this; omega))) (hb i)
      (opNorm_nonneg ..) (exp_pos _).le).trans ?_
  rw [← exp_add, depth_sub_left, depth_add_right e r]
  exact exp_le_exp.mpr (by linarith)

theorem Guard.term_sum_le (hb : Guard e m v σ b h M) (hp : Pole m M) (hi : Inside e m r z)
    (hg : ∀ j, h j < r j) (s : Finset (J → ℤ)) :
    ∑ i ∈ s, opNorm v (termM v σ z M i) ≤ exp ((b + depth e r m) + geo e (r-h)) := by
  refine sum_le_geo e (fun j => sub_pos.mpr (hg j)) m s fun i hi' =>
    ⟨hp i ?_, hb.term_le hp hi i⟩
  intro h
  simp [termM,h] at hi'

theorem Guard.absolute (hb : Guard e m v σ b h M) (hp : Pole m M) (hi : Inside e m r z)
    (hg : ∀ j, h j < r j) :
    AbsoluteM σ z M := by
  intro x y
  constructor
  · intro i him j hj
    have hm := pole_iff.mp hp x y i him j
    by_contra! hn
    have he := hi.eq_rad j (by simp at hm; omega)
    rw [hj, norm_zero] at he
    exact (rad_pos e r j).ne he
  · exact summable_of_sum_le (fun _ => norm_nonneg _) fun s =>
      le_trans (Finset.sum_le_sum fun i _ =>
        by rw [← termM_apply]; exact entry_le_opNorm ..)
        (hb.term_sum_le hp hi hg s)

omit [Fintype X] [Fintype Y] in
theorem AbsoluteM.hasSum (ha : AbsoluteM σ z M) : HasSum (termM v σ z M) (evalM σ z M) := by
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro y
  simp only [Matrix.sum_apply, termM_apply]
  exact (ha x y).hasSum

/-- Only pay mesh cost at infinity. -/
theorem Guard.op_le (hb : Guard e m v σ b h M) (hp : Pole m M) (hi : Inside e m r z)
    (hg : ∀ j, h j < r j) :
    opNorm v (evalM σ z M) ≤ exp (b + depth e r m + if v = none then geo e (r-h) else 0) := by
  refine le_of_tendsto (((continuous_opNorm v).tendsto _).comp
    (hb.absolute hp hi hg).hasSum) (Eventually.of_forall fun s => ?_)
  change opNorm v (∑ i ∈ s, termM v σ z M i) ≤ _
  split
  · exact (opNorm_sum_le ..).trans (hb.term_sum_le hp hi hg s)
  · rename_i hv
    refine ultra_sum_op hv (exp_pos _).le fun i _ => ?_
    by_cases he : coeffM M i = 0
    · simp [termM,he,(exp_pos _).le]
    refine (hb.term_le hp hi i).trans (exp_le_exp.mpr ?_)
    rw [add_zero]
    exact sub_le_self _ (depth_nonneg e (fun j => sub_nonneg.mpr (hg j).le) (hp i he))

/-! ## Budgets -/

open scoped BigOperators

/-- Uniform budget for a family of matrices on this mesh.

`m` is in mesh steps, hence fractional pole allowances are `m/e`.
`b` and `h` respectively offsets and slopes (in original variables).
Weighting by embeddings, i.e., by place multiplicity when repeating
the bound on each embedding above a place. -/
structure GrowthBudget (K : Type) [Field K] [NumberField K] (e : J → ℕ+) where
  m : J → ℤ
  b (v : Option Nat.Primes) : (K →+* completedAt v) → ℝ
  h (v : Option Nat.Primes) : (K →+* completedAt v) → J → ℝ
  m_nonneg : 0 ≤ m
  b_nonneg : ∀ v τ, 0 ≤ b v τ
  h_nonneg : ∀ v τ, 0 ≤ h v τ
  b_summable : Summable (fun v => 𝔼 τ, b v τ)
  h_summable : ∀ j, Summable (fun v => 𝔼 τ, h v τ j)

namespace GrowthBudget

variable [NumberField K] (s : GrowthBudget K e)

/-- The coefficient budget. -/
structure Holds (M : Matrix X Y (Puiseux J K)) : Prop where
  pole : Pole s.m M
  guard : ∀ v σ, Guard e s.m v σ (s.b v σ) (s.h v σ) M

structure Full (M : Matrix X Y (Puiseux J K)) : Prop where
  pole : Pole s.m M
  bulk : ∀ v σ, Bulk e s.m v σ (s.b v σ) (s.h v σ) M

variable {s}

theorem Full.holds (p : s.Full M) : s.Holds M :=
  ⟨p.pole, fun _ _ => (p.bulk ..).guard⟩

theorem Full.mono (p : s.Full M) {t : GrowthBudget K e}
    (hm : s.m ≤ t.m) (hb : ∀ v σ, s.b v σ ≤ t.b v σ) (hh : ∀ v σ, s.h v σ ≤ t.h v σ) :
    t.Full M :=
  ⟨p.pole.mono hm, fun v σ =>
    (p.bulk v σ).mono p.pole hm (hb v σ) (hh v σ) (t.h_nonneg v σ)⟩

variable (s)

theorem shift_sum
    {a : (v : Option Nat.Primes) → (K →+* completedAt v) → ℝ}
    (ha : Summable (fun v => 𝔼 τ, a v τ))
    (c : ℝ) : Summable (fun v => 𝔼 τ, (a v τ + if v = none then c else 0)) := by
  apply (summable_congr_cofinite ?_).mpr ha
  filter_upwards [(Set.finite_singleton (none : Option Nat.Primes)).compl_mem_cofinite] with v hv
  have : v ≠ none := hv
  simp [this]

/-- Unit slope enlargement, only at infinity. -/
def swell : GrowthBudget K e where
  m := s.m
  m_nonneg := s.m_nonneg
  b v τ := s.b v τ + if v = none then geo e 1 else 0
  h v τ j := s.h v τ j + if v = none then 1 else 0
  b_nonneg v τ := add_nonneg (s.b_nonneg ..)
    (by split; exact geo_nonneg _ (fun _ => one_pos); exact le_rfl)
  h_nonneg v τ j := add_nonneg (s.h_nonneg v τ j) (by split <;> simp)
  b_summable := shift_sum s.b_summable _
  h_summable j := shift_sum (a := fun v τ => s.h v τ j) (s.h_summable j) _

theorem Holds.swell {s : GrowthBudget K e} (p : s.Holds M) : s.swell.Full M := by
  refine ⟨p.pole, fun v σ => ?_⟩
  by_cases hv : v = none
  · simp only [GrowthBudget.swell, ite_eq_left hv]
    exact (p.guard v σ).bulk p.pole (d := 1) (fun _ => one_pos)
  · simpa [GrowthBudget.swell,hv] using (p.guard v σ).bulk_nonarch hv

end GrowthBudget

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux
