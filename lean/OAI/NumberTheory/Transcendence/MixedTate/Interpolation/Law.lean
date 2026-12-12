module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Analysis.Complex.Basic

/-!
# Finite laws

We use finite probability calculations (including choosing auxiliary random
configurations), for instance taking laws of products of independent elements
of a number ring and studying expectations against characters.

This module sets up convenient API for such calculations using
`Convexity.StdSimplex`. We make a type synonym for our namespace / dot notation.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset Convexity

/-- A finitely supported probability law. -/
def Law (A : Type*) := StdSimplex ℝ A

namespace Law

variable {A B C M N ι : Type*}

section Basic

def toSimplex (μ : Law A) : StdSimplex ℝ A := μ
def weight (μ : Law A) : A →₀ ℝ := μ.toSimplex.weights
def supp (μ : Law A) : Finset A := μ.weight.support

@[ext] theorem ext {μ ν : Law A} (h : ∀ a, μ.weight a = ν.weight a) :
    μ = ν :=
  StdSimplex.ext (Finsupp.ext h)

theorem nonneg (μ : Law A) (a : A) : 0 ≤ μ.weight a := μ.toSimplex.nonneg a

theorem total (μ : Law A) : ∑ a ∈ μ.supp, μ.weight a = 1 := μ.toSimplex.total

theorem mem_supp {μ : Law A} {a : A} : a ∈ μ.supp ↔ μ.weight a ≠ 0 :=
  Finsupp.mem_support_iff

theorem mem_supp_pos {μ : Law A} {a : A} : a ∈ μ.supp ↔ 0 < μ.weight a :=
  mem_supp.trans (μ.nonneg a).lt_iff_ne'.symm

theorem nonempty (μ : Law A) : μ.supp.Nonempty := μ.toSimplex.support_weights_nonempty

/-! ### Expectation -/

variable [AddCommMonoid M] [Module ℝ M]

def avg (μ : Law A) (f : A → M) : M :=
  ∑ a ∈ μ.supp, μ.weight a • f a

attribute [local instance] ConvexSpace.ofModule IsModuleConvexSpace.of_module in
theorem avg_eq (μ : Law A) (f : A → M) :
    μ.avg f = μ.toSimplex.iConvexComb f :=
  (iConvexComb_eq_sum ..).symm

theorem avg_congr {μ : Law A} {f g : A → M}
    (h : ∀ a ∈ μ.supp, f a = g a) : μ.avg f = μ.avg g :=
  sum_congr rfl fun a ha => by rw [h a ha]

@[simp] theorem avg_const (μ : Law A) (x : M) :
    μ.avg (fun _ => x) = x := by
  rw [avg, ← sum_smul, total, one_smul]

theorem avg_add (μ : Law A) (f g : A → M) :
    μ.avg (fun a => f a + g a) = μ.avg f + μ.avg g := by
  simp only [avg, smul_add, sum_add_distrib]

theorem avg_sub {P : Type*} [AddCommGroup P] [Module ℝ P] (μ : Law A) (f g : A → P) :
    μ.avg (fun a => f a - g a) = μ.avg f - μ.avg g := by
  simp only [avg, smul_sub, sum_sub_distrib]

theorem avg_sum (μ : Law A) (s : Finset ι) (f : A → ι → M) :
    μ.avg (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, μ.avg (fun a => f a i) := by
  simp only [avg, smul_sum]
  rw [sum_comm]

theorem map_avg_linear [AddCommMonoid N] [Module ℝ N]
    (μ : Law A) (L : M →ₗ[ℝ] N) (f : A → M) :
    L (μ.avg f) = μ.avg (fun a => L (f a)) := by
  simp only [avg, map_sum, map_smul]

theorem ofReal_avg (μ : Law A) (f : A → ℝ) :
    ((μ.avg f : ℝ) : ℂ) = μ.avg (fun a => (f a : ℂ)) :=
  map_avg_linear μ Complex.ofRealAm.toLinearMap f

theorem avg_smul {R : Type*} [DistribSMul R M] [SMulCommClass ℝ R M]
    (μ : Law A) (r : R) (f : A → M) :
    μ.avg (fun a => r • f a) = r • μ.avg f := by
  simp only [avg, smul_sum, smul_comm _ r]

theorem avg_smul_const (μ : Law A) (f : A → ℝ) (x : M) :
    μ.avg (fun a => f a • x) = μ.avg f • x := by
  simp only [avg, sum_smul, smul_smul, smul_eq_mul]

section
variable {R : Type*} [CommSemiring R] [Module ℝ R] [SMulCommClass ℝ R R]
theorem avg_const_mul (μ : Law A) (r : R) (f : A → R) :
    μ.avg (fun a => r * f a) = r * μ.avg f :=
  μ.avg_smul r f
theorem avg_mul_const (μ : Law A) (f : A → R) (r : R) :
    μ.avg (fun a => f a * r) = μ.avg f * r := by
  simp only [mul_comm _ r, avg_const_mul]
end

attribute [local instance] ConvexSpace.ofModule in
theorem avg_comm (μ : Law A) (ν : Law B) (f : A → B → M) :
    μ.avg (fun a => ν.avg (f a)) = ν.avg (fun b => μ.avg (fun a => f a b)) := by
  simp only [avg_eq]
  exact iConvexComb_comm ..

theorem avg_eq_sum (μ : Law A) (f : A → M) {s : Finset A} (h : μ.supp ⊆ s) :
    μ.avg f = ∑ a ∈ s, μ.weight a • f a :=
  sum_subset h fun a _ ha => by rw [not_not.mp (mt mem_supp.mpr ha), zero_smul]

theorem avg_ite_eq [DecidableEq A] (μ : Law A) (x : A) (f : A → M) :
    μ.avg (fun a => if a = x then f a else 0) = μ.weight x • f x := by
  simp only [avg, smul_ite, smul_zero, sum_ite_eq', mem_supp]
  split
  · rfl
  · rename_i h; rw [not_not.mp h, zero_smul]

theorem weight_eq [DecidableEq A] (μ : Law A) (x : A) :
    μ.weight x = μ.avg (fun a => if a = x then (1 : ℝ) else 0) := by
  rw [avg_ite_eq, smul_eq_mul, mul_one]

theorem ext_avg {μ ν : Law A}
    (h : ∀ f : A → ℝ, μ.avg f = ν.avg f) : μ = ν := by
  classical
  ext x
  rw [weight_eq μ, weight_eq ν, h]

end Basic

/-! ### Bounds -/

theorem avg_mono (μ : Law A) {f g : A → ℝ}
    (h : ∀ a ∈ μ.supp, f a ≤ g a) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun _ ha => mul_le_mul_of_nonneg_left (h _ ha) (μ.nonneg _)

theorem avg_nonneg (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) : 0 ≤ μ.avg f :=
  (μ.avg_const 0).symm.trans_le (μ.avg_mono h)

theorem avg_le (μ : Law A) {f : A → ℝ} {r : ℝ}
    (h : ∀ a ∈ μ.supp, f a ≤ r) : μ.avg f ≤ r :=
  (μ.avg_mono h).trans_eq (μ.avg_const r)

theorem avg_pos_iff (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) :
    0 < μ.avg f ↔ ∃ a ∈ μ.supp, 0 < f a := by
  refine ⟨fun h' => ?_, ?_⟩
  · by_contra! hn
    exact h'.not_ge (μ.avg_le hn)
  · rintro ⟨a,ha,hfa⟩
    exact sum_pos' (fun _ hx => mul_nonneg (μ.nonneg _) (h _ hx))
      ⟨a,ha,mul_pos (mem_supp_pos.mp ha) hfa⟩

theorem single_le_avg (μ : Law A) {f : A → ℝ}
    (h : ∀ a ∈ μ.supp, 0 ≤ f a) (a : A) :
    μ.weight a * f a ≤ μ.avg f := by
  classical
  rw [← smul_eq_mul, ← avg_ite_eq]
  exact μ.avg_mono fun x hx => by split; exact le_rfl; exact h _ hx

theorem sq_avg_le (μ : Law A) (f : A → ℝ) :
    μ.avg f ^ 2 ≤ μ.avg (fun a => f a ^ 2) := by
  have h : 0 ≤ μ.avg (fun a => (f a - μ.avg f)^2) :=
    μ.avg_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, avg_add, avg_sub, avg_mul_const, avg_const_mul, avg_const] at h
  linarith

section
variable [SeminormedAddCommGroup M] [NormedSpace ℝ M]

theorem norm_avg (μ : Law A) (f : A → M) :
    ‖μ.avg f‖ ≤ μ.avg (fun a => ‖f a‖) := by
  refine norm_sum_le_of_le _ fun a _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (μ.nonneg _), smul_eq_mul]

theorem norm_avg_le (μ : Law A) {f : A → M} {r : ℝ}
    (h : ∀ a ∈ μ.supp, ‖f a‖ ≤ r) : ‖μ.avg f‖ ≤ r :=
  (μ.norm_avg f).trans (μ.avg_le h)

theorem sq_norm_avg_le (μ : Law A) (f : A → M) :
    ‖μ.avg f‖ ^ 2 ≤ μ.avg (fun a => ‖f a‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (μ.norm_avg f) _).trans (μ.sq_avg_le _)
end

variable [AddCommMonoid M] [Module ℝ M]

/-! ### Basic constructions -/

def single (a : A) : Law A := StdSimplex.single a

def map (μ : Law A) (f : A → B) : Law B := μ.toSimplex.map f

def bind (μ : Law A) (ν : A → Law B) : Law B :=
  (μ.toSimplex.iConvexComb (fun a => (ν a).toSimplex) : StdSimplex ℝ B)

section
attribute [local instance] ConvexSpace.ofModule

@[simp] theorem avg_single (a : A) (f : A → M) :
    (single a).avg f = f a := by
  rw [avg_eq]
  exact iConvexComb_single _ _

@[simp] theorem avg_map (μ : Law A) (f : A → B) (g : B → M) :
    (μ.map f).avg g = μ.avg (fun a => g (f a)) := by
  simp only [avg_eq]
  exact iConvexComb_map _ _ _

@[simp] theorem avg_bind (μ : Law A) (ν : A → Law B) (g : B → M) :
    (μ.bind ν).avg g = μ.avg (fun a => (ν a).avg g) := by
  simp only [avg_eq]
  exact (iConvexComb_assoc _ _ _).symm
end

@[simp] theorem weight_bind (μ : Law A) (ν : A → Law B) (b : B) :
    (μ.bind ν).weight b = μ.avg (fun a => (ν a).weight b) := by
  classical
  simp only [weight_eq, avg_bind]

@[simp] theorem supp_single (a : A) : (single a).supp = {a} := by
  classical
  ext x
  simp [mem_supp, weight_eq, eq_comm]

@[simp] theorem mem_supp_bind {μ : Law A} {ν : A → Law B} {b : B} :
    b ∈ (μ.bind ν).supp ↔ ∃ a ∈ μ.supp, b ∈ (ν a).supp := by
  simp only [mem_supp_pos, weight_bind]
  rw [avg_pos_iff _ (fun _ _ => nonneg ..)]
  simp only [mem_supp_pos]

@[simp] theorem mem_supp_map {μ : Law A} {f : A → B} {b : B} :
    b ∈ (μ.map f).supp ↔ ∃ a ∈ μ.supp, f a = b := by
  have e : μ.map f = μ.bind (fun a => single (f a)) := ext_avg fun _ => by simp
  simp [e, eq_comm]

theorem weight_map_of_injective (μ : Law A) {f : A → B}
    (h : Function.Injective f) (a : A) :
    (μ.map f).weight (f a) = μ.weight a := by
  classical
  simp only [weight_eq, avg_map, h.eq_iff]

@[simp] theorem map_map (μ : Law A) (f : A → B) (g : B → C) :
    (μ.map f).map g = μ.map (fun a => g (f a)) :=
  μ.toSimplex.map_map ..

theorem map_congr {μ : Law A} {f g : A → B}
    (h : ∀ a ∈ μ.supp, f a = g a) : μ.map f = μ.map g :=
  ext_avg fun _ => by
    rw [avg_map, avg_map]
    exact avg_congr fun a ha => by rw [h a ha]

@[simp] theorem map_id (μ : Law A) : μ.map (fun a => a) = μ :=
  μ.toSimplex.map_id

/-! ### Explicit weights -/

def ofWeights (s : Finset A) (w : A → ℝ) (hs : ∀ a, w a ≠ 0 → a ∈ s)
    (hw : ∀ a, 0 ≤ w a) (ht : ∑ a ∈ s, w a = 1) : Law A :=
  StdSimplex.mk (Finsupp.onFinset s w hs) hw (by
    exact (Finsupp.sum_onFinset _ _ _ (fun _ r => r) (fun _ _ => rfl)).trans ht)

@[simp] theorem weight_ofWeights (s : Finset A) (w : A → ℝ) (hs hw ht) (a : A) :
    (ofWeights s w hs hw ht).weight a = w a := rfl

section Tilt
variable (μ : Law A) (w : A → ℝ) (hw : ∀ a ∈ μ.supp, 0 ≤ w a) (h : 0 < μ.avg w)

include hw h

/-- Reweight and normalize. -/
def tilt : Law A :=
  ofWeights μ.supp (fun a => μ.weight a * w a / μ.avg w)
    (fun _ ha => mem_supp.mpr fun e => ha (by rw [e, zero_mul, zero_div]))
    (fun a => by
      rcases eq_or_ne (μ.weight a) 0 with e|e
      · rw [e, zero_mul, zero_div]
      · exact div_nonneg (mul_nonneg (μ.nonneg _) (hw a (mem_supp.mpr e))) h.le)
    (by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ h.ne')

@[simp] theorem weight_tilt (a : A) :
    (μ.tilt w hw h).weight a = μ.weight a * w a / μ.avg w := rfl

@[simp] theorem mem_supp_tilt {a : A} :
    a ∈ (μ.tilt w hw h).supp ↔ a ∈ μ.supp ∧ w a ≠ 0 := by
  simp [mem_supp, h.ne']

theorem avg_tilt (f : A → M) :
    (μ.tilt w hw h).avg f = (μ.avg w)⁻¹ • μ.avg (fun a => w a • f a) := by
  rw [avg_eq_sum _ _ (s := μ.supp) (fun _ ha => ((mem_supp_tilt ..).mp ha).1),
    avg_eq_sum (M := M) μ _ (s := μ.supp) (Subset.refl _), smul_sum]
  simp only [weight_tilt, smul_smul, div_eq_mul_inv, mul_comm _ (μ.avg w)⁻¹]

theorem smul_avg_tilt (f : A → M) :
    μ.avg w • (μ.tilt w hw h).avg f = μ.avg (fun a => w a • f a) := by
  rw [avg_tilt, smul_inv_smul₀ h.ne']

end Tilt

open Classical in
def uniformOn (s : Finset A) (hs : s.Nonempty) : Law A :=
  ofWeights s (fun a => if a ∈ s then (#s : ℝ)⁻¹ else 0)
    (fun _ h => by_contra fun hn => h (ite_eq_right hn))
    (fun _ => by split <;> positivity)
    (by
      rw [sum_congr rfl (g := fun _ => (#s : ℝ)⁻¹) (fun _ ha => ite_eq_left ha),
        sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast (card_pos.mpr hs).ne')

theorem weight_uniformOn (s : Finset A) (hs : s.Nonempty) (a : A) [Decidable (a ∈ s)] :
    (uniformOn s hs).weight a = if a ∈ s then (#s : ℝ)⁻¹ else 0 := by
  simp only [uniformOn, weight_ofWeights]
  congr

@[simp] theorem supp_uniformOn (s : Finset A) (hs : s.Nonempty) :
    (uniformOn s hs).supp = s := by
  classical
  ext
  simp [mem_supp, weight_uniformOn, (card_pos.mpr hs).ne']

theorem avg_uniformOn (s : Finset A) (hs : s.Nonempty) (f : A → M) :
    (uniformOn s hs).avg f = (#s : ℝ)⁻¹ • ∑ a ∈ s, f a := by
  classical
  rw [avg, supp_uniformOn, smul_sum]
  exact sum_congr rfl (fun _ ha => by rw [weight_uniformOn, ite_eq_left ha])

section
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

variable (A) in
def uniform : Law A := uniformOn univ univ_nonempty

@[simp] theorem weight_uniform (a : A) :
    (uniform A).weight a = (Fintype.card A : ℝ)⁻¹ := by
  classical
  simp [uniform, weight_uniformOn]

@[simp] theorem supp_uniform : (uniform A).supp = univ := supp_uniformOn ..

theorem avg_uniform (f : A → M) :
    (uniform A).avg f = (Fintype.card A : ℝ)⁻¹ • ∑ a, f a := by
  simp [uniform, avg_uniformOn]

theorem uniform_map (e : A ≃ B) : (uniform A).map e = uniform B := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [weight_map_of_injective _ e.injective, weight_uniform, weight_uniform, Fintype.card_congr e]

theorem avg_equiv (e : A ≃ B) (f : B → M) :
    (uniform A).avg (fun a => f (e a)) = (uniform B).avg f := by
  rw [← uniform_map e, avg_map]
end

/-! ### Independent laws -/

def prod (μ : Law A) (ν : Law B) : Law (A × B) :=
  μ.bind fun a => ν.map (Prod.mk a)

theorem avg_prod (μ : Law A) (ν : Law B) (f : A × B → M) :
    (μ.prod ν).avg f = μ.avg fun a => ν.avg fun b => f (a,b) := by
  simp only [prod, avg_bind, avg_map]

@[simp] theorem weight_prod (μ : Law A) (ν : Law B) (x : A × B) :
    (μ.prod ν).weight x = μ.weight x.1 * ν.weight x.2 := by
  classical
  obtain ⟨a,b⟩ := x
  have h (i : A) (j : B) : (if (i,j) = (a,b) then (1:ℝ) else 0) =
      (if i = a then 1 else 0) * (if j = b then 1 else 0) := by
    by_cases i = a <;> simp [*]
  simp only [weight_eq, avg_prod, h]
  rw [← avg_mul_const]
  refine avg_congr fun _ _ => ?_
  rw [← avg_const_mul]

@[simp] theorem supp_prod (μ : Law A) (ν : Law B) :
    (μ.prod ν).supp = μ.supp ×ˢ ν.supp := by
  ext
  simp [mem_supp]

theorem map_equiv_eq (μ : Law A) (ν : Law B) (e : A ≃ B)
    (h : ∀ a, μ.weight a = ν.weight (e a)) :
    μ.map e = ν := by
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [weight_map_of_injective _ e.injective, h]

section Independent
variable [Fintype ι]

section Pi
variable {X Y : ι → Type*}

open Classical in
def pi (μ : ∀ i, Law (X i)) : Law (∀ i, X i) :=
  ofWeights (Fintype.piFinset (fun i => (μ i).supp)) (fun x => ∏ i, (μ i).weight (x i))
    (fun _ h => Fintype.mem_piFinset.mpr fun i =>
      mem_supp.mpr (prod_ne_zero_iff.mp h i (mem_univ _)))
    (fun _ => prod_nonneg (fun _ _ => nonneg ..))
    (by rw [← prod_univ_sum]; simp [total])

@[simp] theorem weight_pi (μ : ∀ i, Law (X i)) (x : ∀ i, X i) :
    (pi μ).weight x = ∏ i, (μ i).weight (x i) := rfl

@[simp] theorem mem_supp_pi {μ : ∀ i, Law (X i)} {x : ∀ i, X i} :
    x ∈ (pi μ).supp ↔ ∀ i, x i ∈ (μ i).supp := by
  simp only [mem_supp, weight_pi, prod_ne_zero_iff, mem_univ, forall_true_left]

theorem supp_pi [DecidableEq ι] (μ : ∀ i, Law (X i)) :
    (pi μ).supp = Fintype.piFinset (fun i => (μ i).supp) := by
  ext
  simp

theorem pi_avg_prod {R : Type*} [CommSemiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (μ : ∀ i, Law (X i)) (f : ∀ i, X i → R) :
    (pi μ).avg (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).avg (f i) := by
  classical
  simp only [avg, supp_pi, weight_pi, prod_univ_sum, prod_smul]

theorem eq_pi (ν : Law (∀ i, X i)) (μ : ∀ i, Law (X i))
    (h : ∀ f : ∀ i, X i → ℝ, ν.avg (fun x => ∏ i, f i (x i)) =
      ∏ i, (μ i).avg (f i)) :
    ν = pi μ := by
  classical
  ext x
  rw [weight_pi, weight_eq ν]
  simp_rw [weight_eq (μ _), ← h]
  exact avg_congr fun _ _ => by simp [prod_boole, funext_iff]

theorem pi_map (μ : ∀ i, Law (X i)) (f : ∀ i, X i → Y i) :
    (pi μ).map (fun x i => f i (x i)) = pi (fun i => (μ i).map (f i)) := by
  refine eq_pi _ _ fun g => ?_
  simp only [avg_map]
  exact pi_avg_prod μ (fun i x => g i (f i x))

theorem pi_bind (μ : ∀ i, Law (X i)) (ν : ∀ i, X i → Law (Y i)) :
    (pi μ).bind (fun x => pi (fun i => ν i (x i))) =
      pi (fun i => (μ i).bind (ν i)) := by
  refine eq_pi _ _ fun f => ?_
  simp only [avg_bind]
  rw [← pi_avg_prod μ (fun i x => (ν i x).avg (f i))]
  exact avg_congr fun _ _ => pi_avg_prod _ _

end Pi

variable {κ : Type*} [Fintype κ]

theorem pi_swap {X : ι → κ → Type*} (μ : ∀ i j, Law (X i j)) :
    (pi (fun i => pi (μ i))).map (fun x j i => x i j) = pi (fun j => pi (fun i => μ i j)) := by
  refine map_equiv_eq _ _ (Equiv.piComm X) fun x => ?_
  simp only [weight_pi]
  rw [prod_comm]
  rfl

theorem pi_reindex (μ : ι → Law A) {e : κ → ι} (h : Function.Injective e) :
    (pi μ).map (fun x j => x (e j)) = pi (fun j => μ (e j)) := by
  classical
  refine eq_pi _ _ fun f => ?_
  rw [avg_map]
  let g := Function.extend e f (fun _ _ => (1 : ℝ))
  have ge j : g (e j) = f j := h.extend_apply ..
  have g1 i (hi : i ∉ univ.image e) : g i = fun _ => 1 :=
    Function.extend_apply' _ _ _ (by simpa using hi)
  rw [show (fun x : ι → A => ∏ j, f j (x (e j))) = (fun x => ∏ i, g i (x i)) from ?_,
    pi_avg_prod]
  · rw [← prod_subset (subset_univ (univ.image e))
        (fun i _ hi => by rw [g1 i hi, avg_const]),
      prod_image h.injOn]
    simp_rw [ge]
  · funext x
    symm
    rw [← prod_subset (subset_univ (univ.image e)) (fun i _ hi => by rw [g1 i hi]),
      prod_image h.injOn]
    simp_rw [ge]

theorem pi_proj {X : ι → Type*} (μ : ∀ i, Law (X i)) (i : ι) :
    (pi μ).map (fun x => x i) = μ i := by
  classical
  refine ext_avg fun f => ?_
  let g : ∀ j, X j → ℝ := Pi.mulSingle i f
  have gi : g i = f := by simp [g]
  have gj j (h : j ≠ i) : g j = fun _ => 1 := Pi.mulSingle_eq_of_ne h _
  rw [avg_map, show (fun x : ∀ j, X j => f (x i)) = (fun x => ∏ j, g j (x j)) from ?_,
    pi_avg_prod, prod_eq_single_of_mem i (mem_univ _)
      (fun j _ hj => by rw [gj j hj, avg_const]), gi]
  funext x
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by rw [gj j hj]), gi]

/-- Law of `n` iid samples. -/
def iid (μ : Law A) (n : ℕ) : Law (Fin n → A) := pi (fun _ => μ)

@[simp] theorem weight_iid (μ : Law A) {n : ℕ} (x : Fin n → A) :
    (μ.iid n).weight x = ∏ i, μ.weight (x i) := rfl

@[simp] theorem mem_supp_iid {μ : Law A} {n : ℕ} {x : Fin n → A} :
    x ∈ (μ.iid n).supp ↔ ∀ i, x i ∈ μ.supp :=
  mem_supp_pi

@[simp] theorem avg_iid_zero (μ : Law A) (f : (Fin 0 → A) → M) :
    (μ.iid 0).avg f = f Fin.elim0 := by
  exact (avg_congr (fun _ _ => congrArg f (Subsingleton.elim ..))).trans (avg_const ..)

theorem avg_iid_succ (μ : Law A) {n : ℕ} (f : (Fin (n+1) → A) → M) :
    (μ.iid (n+1)).avg f = μ.avg fun a => (μ.iid n).avg fun x => f (Fin.cons a x) := by
  have e : (μ.prod (μ.iid n)).map (fun x => Fin.cons x.1 x.2) = μ.iid (n+1) := by
    refine map_equiv_eq _ _ (Fin.consEquiv (fun _ => A)) fun x => ?_
    simp [Fin.prod_univ_succ]
  rw [← e, avg_map, avg_prod]

theorem avg_iid_add (μ : Law A) (m n : ℕ) (f : (Fin (m+n) → A) → M) :
    (μ.iid (m+n)).avg f = (μ.iid m).avg fun x => (μ.iid n).avg fun y => f (Fin.append x y) := by
  have e : ((μ.iid m).prod (μ.iid n)).map (fun x => Fin.append x.1 x.2) = μ.iid (m+n) := by
    refine map_equiv_eq _ _ (Fin.appendEquiv m n) fun x => ?_
    simp [Fin.prod_univ_add]
  rw [← e, avg_map, avg_prod]

theorem iid_map (μ : Law A) (n : ℕ) (f : A → B) :
    (μ.map f).iid n = (μ.iid n).map (fun x i => f (x i)) :=
  (pi_map _ _).symm

end Independent

/-! ### Event probabilities -/

open Classical in
def prob (μ : Law A) (p : A → Prop) : ℝ :=
  μ.avg (fun a => if p a then 1 else 0)

theorem prob_eq (μ : Law A) (p : A → Prop) [DecidablePred p] :
    μ.prob p = μ.avg (fun a => if p a then 1 else 0) := by
  unfold prob
  exact avg_congr fun _ _ => by split <;> simp [*]

theorem prob_sum (μ : Law A) (p : A → Prop) [DecidablePred p] :
    μ.prob p = ∑ a ∈ μ.supp.filter p, μ.weight a := by
  simp [prob_eq, avg, mul_ite, sum_filter]

theorem prob_nonneg (μ : Law A) (p : A → Prop) : 0 ≤ μ.prob p := by
  classical
  rw [prob_eq]
  exact μ.avg_nonneg (fun _ _ => by split <;> norm_num)

theorem prob_le_one (μ : Law A) (p : A → Prop) : μ.prob p ≤ 1 := by
  classical
  rw [prob_eq]
  exact μ.avg_le (fun _ _ => by split <;> norm_num)

theorem prob_mono (μ : Law A) {p q : A → Prop}
    (h : ∀ a ∈ μ.supp, p a → q a) : μ.prob p ≤ μ.prob q := by
  classical
  rw [prob_eq, prob_eq]
  refine μ.avg_mono fun a ha => ?_
  by_cases hp : p a
  · simp [hp, h a ha hp]
  · rw [ite_eq_right hp]
    split <;> norm_num

theorem prob_pos (μ : Law A) (p : A → Prop) :
    0 < μ.prob p ↔ ∃ a ∈ μ.supp, p a := by
  classical
  rw [prob_eq, avg_pos_iff _ (by intros; split <;> norm_num)]
  exact exists_congr fun a => and_congr_right fun _ => by split <;> simp [*]

theorem prob_not (μ : Law A) (p : A → Prop) :
    μ.prob (fun a => ¬ p a) = 1 - μ.prob p := by
  classical
  rw [eq_sub_iff_add_eq, prob_eq, prob_eq, ← avg_add]
  exact (avg_congr (fun a _ => by by_cases p a <;> simp [*])).trans (μ.avg_const 1)

@[simp] theorem prob_eq_weight (μ : Law A) (a : A) :
    μ.prob (· = a) = μ.weight a := by
  classical
  rw [prob_eq, weight_eq]

@[simp] theorem prob_map (μ : Law A) (f : A → B) (p : B → Prop) :
    (μ.map f).prob p = μ.prob (fun a => p (f a)) := by
  simp [prob]

@[simp] theorem prob_bind (μ : Law A) (ν : A → Law B) (p : B → Prop) :
    (μ.bind ν).prob p = μ.avg (fun a => (ν a).prob p) := by
  simp [prob]

theorem weight_map (μ : Law A) (f : A → B) (b : B) :
    (μ.map f).weight b = μ.prob (fun a => f a = b) := by
  rw [← prob_eq_weight, prob_map]

theorem prob_markov (μ : Law A) (p : A → Prop) {f : A → ℝ}
    (hf : ∀ a ∈ μ.supp, 0 ≤ f a) (c : ℝ)
    (h : ∀ a ∈ μ.supp, p a → c ≤ f a) :
    μ.prob p * c ≤ μ.avg f := by
  classical
  rw [prob_eq, ← avg_mul_const]
  refine μ.avg_mono fun a ha => ?_
  split
  · rename_i hp; simpa using h a ha hp
  · simpa using hf a ha

theorem union_bound (μ : Law A) {p : A → Prop} (s : Finset ι) (q : ι → A → Prop)
    (h : ∀ a ∈ μ.supp, p a → ∃ i ∈ s, q i a) :
    μ.prob p ≤ ∑ i ∈ s, μ.prob (q i) := by
  classical
  let f a i : ℝ := if q i a then 1 else 0
  have nonneg a i : 0 ≤ f a i := by unfold f; split <;> norm_num
  simp only [prob_eq]
  rw [← avg_sum μ s f]
  refine μ.avg_mono fun a ha => ?_
  split
  · rename_i hp
    obtain ⟨i,hi,hq⟩ := h a ha hp
    simpa [f,hq] using single_le_sum (fun j _ => nonneg a j) hi
  · exact sum_nonneg fun _ _ => nonneg _ _

theorem prob_uniformOn (s : Finset A) (hs : s.Nonempty) (p : A → Prop) [DecidablePred p] :
    (uniformOn s hs).prob p = (#(s.filter p) : ℝ) / #s := by
  rw [prob_eq, avg_uniformOn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

/-! ### Conditioning -/

open Classical in
def given (μ : Law A) (p : A → Prop) (hp : 0 < μ.prob p) : Law A :=
  μ.tilt (fun a => if p a then 1 else 0) (fun _ _ => by split <;> norm_num) hp

variable (μ : Law A) (p : A → Prop) (hp : 0 < μ.prob p)

theorem weight_given (a : A) [Decidable (p a)] :
    (μ.given p hp).weight a = (if p a then μ.weight a else 0) / μ.prob p := by
  erw [given, weight_tilt]
  change _ / μ.prob p = _
  by_cases p a <;> simp [*]

@[simp] theorem mem_supp_given {a : A} :
    a ∈ (μ.given p hp).supp ↔ a ∈ μ.supp ∧ p a := by
  classical
  exact (mem_supp_tilt μ (fun x => if p x then 1 else 0) _
    (show 0 < μ.avg (fun x => if p x then 1 else 0) from hp)).trans
    (by by_cases h : p a <;> simp [h])

theorem smul_avg_given [DecidablePred p] (f : A → M) :
    μ.prob p • (μ.given p hp).avg f = μ.avg (fun a => if p a then f a else 0) := by
  erw [given, prob, smul_avg_tilt]
  exact avg_congr fun a _ => by by_cases p a <;> simp [*]

theorem given_eq_restrict (h : ∃ a ∈ {a | p a}, μ.toSimplex.weights a ≠ 0) :
    (μ.given p hp).toSimplex = μ.toSimplex.restrict {a | p a} h := by
  classical
  ext a
  rw [StdSimplex.weights_restrict, Finsupp.sum_filter_index, Finsupp.support_filter,
    Finsupp.smul_apply, Finsupp.filter_apply]
  change (μ.given p hp).weight a = _
  rw [weight_given, prob_sum, div_eq_mul_inv, mul_comm]
  rfl

theorem norm_avg_given_sub {P : Type*} [SeminormedAddCommGroup P] [NormedSpace ℝ P]
    {f : A → P} {r : ℝ} (h : ∀ a ∈ μ.supp, ‖f a‖ ≤ r) :
    ‖(μ.given p hp).avg f - μ.avg f‖ ≤ 2 * (1 - μ.prob p) * r := by
  classical
  let x := (μ.given p hp).avg f
  have hx : ‖x‖ ≤ r := norm_avg_le _ (fun a ha => h a ((mem_supp_given ..).mp ha).1)
  have h0 : μ.avg (fun a => if p a then x - f a else 0) = 0 := by
    rw [← smul_avg_given μ p hp, avg_sub, avg_const]
    simp [x]
  calc
    _ = ‖μ.avg (fun a => if ¬p a then x - f a else 0)‖ := by
      congr 1
      calc
        _ = μ.avg (fun a => x - f a) := by rw [avg_sub, avg_const]
        _ = μ.avg (fun a => if p a then x - f a else 0) +
              μ.avg (fun a => if ¬p a then x - f a else 0) := by
            rw [← avg_add]
            exact avg_congr fun a _ => by by_cases p a <;> simp [*]
        _ = _ := by rw [h0, zero_add]
    _ ≤ _ := by
      rw [← prob_not, mul_comm 2, mul_assoc, prob_eq, ← avg_mul_const]
      refine (norm_avg ..).trans (μ.avg_mono fun a ha => ?_)
      split
      · rw [one_mul, two_mul]
        exact (norm_sub_le ..).trans (add_le_add hx (h a ha))
      · simp

end Law
end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
