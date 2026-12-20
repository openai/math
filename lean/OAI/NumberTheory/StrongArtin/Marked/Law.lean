module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
Finitely supported probability laws and averaging. Thin interface over `StdSimplex`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.StrongArtin.Marked

open Convexity

/-- Finitely supported probability distribution. -/
def Law (X : Type*) := StdSimplex ℝ X

namespace Law

open Finset

variable {X Y : Type*} (μ : Law X)

def simplex : StdSimplex ℝ X := μ

def weight (x : X) : ℝ := μ.simplex.weights x

def support : Finset X := μ.simplex.weights.support

@[ext]
lemma ext {μ ν : Law X} (h : ∀ x, μ.weight x = ν.weight x) : μ = ν :=
  StdSimplex.ext (Finsupp.ext h)

lemma weight_nonneg (x : X) : 0 ≤ μ.weight x := μ.simplex.nonneg x

lemma mem_support {x : X} : x ∈ μ.support ↔ 0 < μ.weight x :=
  Finsupp.mem_support_iff.trans (μ.weight_nonneg x).lt_iff_ne'.symm

lemma weight_pos {x : X} (h : x ∈ μ.support) : 0 < μ.weight x :=
  μ.mem_support.mp h

lemma weight_eq_zero {x : X} (h : x ∉ μ.support) : μ.weight x = 0 :=
  not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)

@[simp]
lemma total : ∑ x ∈ μ.support, μ.weight x = 1 := μ.simplex.total

lemma support_nonempty : μ.support.Nonempty := μ.simplex.support_weights_nonempty

include μ in
lemma nonempty : Nonempty X := μ.simplex.nonempty

/-! ## Average -/

variable {E F : Type*}

section
variable [AddCommGroup E] [Module ℝ E]

def avg (f : X → E) : E := ∑ x ∈ μ.support, μ.weight x • f x

lemma avg_eq_sum (f : X → E) (s : Finset X) (hs : μ.support ⊆ s) :
    μ.avg f = ∑ x ∈ s, μ.weight x • f x :=
  sum_subset hs fun _ _ hx => by rw [μ.weight_eq_zero hx, zero_smul]

lemma avg_univ [Fintype X] (f : X → E) :
    μ.avg f = ∑ x, μ.weight x • f x :=
  μ.avg_eq_sum f _ (subset_univ _)

lemma avg_congr {f g : X → E} (h : ∀ x ∈ μ.support, f x = g x) :
    μ.avg f = μ.avg g :=
  sum_congr rfl fun x hx => by rw [h x hx]

@[simp]
lemma avg_const (c : E) : μ.avg (fun _ => c) = c := by
  rw [avg, ← sum_smul, total, one_smul]

@[simp]
lemma avg_add (f g : X → E) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp [avg, smul_add, sum_add_distrib]

@[simp]
lemma avg_neg (f : X → E) : μ.avg (fun x => -f x) = - μ.avg f := by simp [avg]

@[simp]
lemma avg_sub (f g : X → E) :
    μ.avg (fun x => f x - g x) = μ.avg f - μ.avg g := by simp [sub_eq_add_neg]

lemma avg_sum (s : Finset Y) (f : Y → X → E) :
    μ.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.avg (f i) := by
  simp only [avg, smul_sum]
  exact sum_comm

lemma avg_map_linear [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (f : X → E) :
    μ.avg (fun x => L (f x)) = L (μ.avg f) := by simp [avg]

lemma avg_comm (ν : Law Y) (f : X → Y → E) :
    μ.avg (fun x => ν.avg (f x)) = ν.avg (fun y => μ.avg (fun x => f x y)) := by
  simp only [avg, smul_sum, smul_comm (μ.weight _) (ν.weight _)]
  exact sum_comm

variable {K : Type*} [Semiring K] [Module K E]

@[simp]
lemma avg_smul [SMulCommClass ℝ K E] (c : K) (f : X → E) :
    μ.avg (fun x => c • f x) = c • μ.avg f := by
  simp only [avg, smul_sum, smul_comm _ c]

/-- Average as a linear map. Pass scalar type as argument. -/
def avgLinear (R : Type*) [Semiring R] [Module R E] [SMulCommClass ℝ R E] :
    (X → E) →ₗ[R] E where
  toFun := μ.avg
  map_add' := μ.avg_add
  map_smul' := μ.avg_smul

@[simp]
lemma avgLinear_apply [SMulCommClass ℝ K E] (f : X → E) :
    μ.avgLinear K f = μ.avg f := rfl

@[simp]
lemma avg_smul_const {R : Type*} [Ring R] [Algebra ℝ R] [Module R E]
    [IsScalarTower ℝ R E] (f : X → R) (c : E) :
    μ.avg (fun x => f x • c) = μ.avg f • c := by simp [avg, sum_smul, smul_assoc]

lemma avg_apply {I : Type*} {G : I → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module ℝ (G i)] (f : X → ∀ i, G i) (i : I) :
    μ.avg f i = μ.avg (fun x => f x i) := by simp [avg]
end

section
variable {K : Type*} [Ring K] [Algebra ℝ K]

@[simp]
lemma avg_const_mul (c : K) (f : X → K) :
    μ.avg (fun x => c * f x) = c * μ.avg f := μ.avg_smul c f

@[simp]
lemma avg_mul_const (f : X → K) (c : K) :
    μ.avg (fun x => f x * c) = μ.avg f * c := μ.avg_smul_const f c
end

@[simp]
lemma avg_div {K : Type*} [Field K] [Algebra ℝ K] (f : X → K) (c : K) :
    μ.avg (fun x => f x / c) = μ.avg f / c := by simp [div_eq_mul_inv]

open scoped ComplexConjugate

@[simp]
lemma avg_conj (f : X → ℂ) : μ.avg (fun x => conj (f x)) = conj (μ.avg f) := by simp [avg]

@[simp]
lemma avg_ofReal (f : X → ℝ) : μ.avg (fun x => (f x : ℂ)) = Complex.ofReal (μ.avg f) := by simp [avg]

@[simp]
lemma avg_re (f : X → ℂ) : μ.avg (fun x => (f x).re) = (μ.avg f).re := by simp [avg]

@[simp]
lemma avg_im (f : X → ℂ) : μ.avg (fun x => (f x).im) = (μ.avg f).im := by simp [avg]

section
variable {f g : X → ℝ} {c : ℝ}

lemma avg_mono (h : ∀ x ∈ μ.support, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (μ.weight_nonneg x)

lemma avg_le (h : ∀ x ∈ μ.support, f x ≤ c) : μ.avg f ≤ c :=
  (μ.avg_mono h).trans_eq (μ.avg_const c)

lemma le_avg (h : ∀ x ∈ μ.support, c ≤ f x) : c ≤ μ.avg f :=
  (μ.avg_const c).symm.trans_le (μ.avg_mono h)

lemma avg_nonneg (h : ∀ x ∈ μ.support, 0 ≤ f x) : 0 ≤ μ.avg f := μ.le_avg h

lemma avg_lt_avg (h : ∀ x ∈ μ.support, f x < g x) : μ.avg f < μ.avg g :=
  sum_lt_sum_of_nonempty μ.support_nonempty fun x hx =>
    mul_lt_mul_of_pos_left (h x hx) (μ.weight_pos hx)

lemma avg_pos (h : ∀ x ∈ μ.support, 0 < f x) : 0 < μ.avg f :=
  (μ.avg_const 0).symm.trans_lt (μ.avg_lt_avg h)

lemma avg_pos_iff (h : ∀ x ∈ μ.support, 0 ≤ f x) :
    0 < μ.avg f ↔ ∃ x ∈ μ.support, 0 < f x :=
  (sum_pos_iff_of_nonneg fun x hx => mul_nonneg (μ.weight_nonneg x) (h x hx)).trans
    (exists_congr fun _ => and_congr_right fun hx => mul_pos_iff_of_pos_left (μ.weight_pos hx))

lemma weight_mul_le_avg (h : ∀ x ∈ μ.support, 0 ≤ f x) (x : X) :
    μ.weight x * f x ≤ μ.avg f := by
  by_cases hx : x ∈ μ.support
  · exact single_le_sum (f := fun y => μ.weight y * f y)
      (fun y hy => mul_nonneg (μ.weight_nonneg y) (h y hy)) hx
  rw [μ.weight_eq_zero hx, zero_mul]
  exact μ.avg_nonneg h

lemma exists_avg_le (f : X → ℝ) : ∃ x ∈ μ.support, μ.avg f ≤ f x := by
  obtain ⟨x,hx,h⟩ := μ.support.exists_max_image f μ.support_nonempty
  exact ⟨x,hx,μ.avg_le h⟩

lemma exists_le_avg (f : X → ℝ) : ∃ x ∈ μ.support, f x ≤ μ.avg f := by
  obtain ⟨x,hx,h⟩ := μ.support.exists_min_image f μ.support_nonempty
  exact ⟨x,hx,μ.le_avg h⟩
end

section
variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_avg_le (f : X → E) : ‖μ.avg f‖ ≤ μ.avg (fun x => ‖f x‖) := by
  refine (norm_sum_le ..).trans ?_
  simp [avg, norm_smul, abs_of_nonneg (μ.weight_nonneg _)]
end

lemma avg_sq_le_mul {f g r : X → ℝ}
    (hf : ∀ x ∈ μ.support, 0 ≤ f x) (hg : ∀ x ∈ μ.support, 0 ≤ g x)
    (h : ∀ x ∈ μ.support, r x ^ 2 ≤ f x * g x) :
    μ.avg r ^ 2 ≤ μ.avg f * μ.avg g := by
  simp only [avg, smul_eq_mul]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x hx => mul_nonneg (μ.weight_nonneg x) (hf x hx))
    (fun x hx => mul_nonneg (μ.weight_nonneg x) (hg x hx)) ?_
  intro x hx
  rw [mul_pow, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)

lemma cs (f g : X → ℝ) :
    μ.avg (fun x => f x * g x) ^ 2 ≤ μ.avg (fun x => f x ^ 2) * μ.avg (fun x => g x ^ 2) :=
  μ.avg_sq_le_mul (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun _ _ => (mul_pow ..).le)

lemma sq_avg_le (f : X → ℝ) : μ.avg f ^ 2 ≤ μ.avg (fun x => f x ^ 2) := by
  simpa using μ.cs f (fun _ => 1)

lemma sq_norm_avg_le [SeminormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) :
    ‖μ.avg f‖ ^ 2 ≤ μ.avg (fun x => ‖f x‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (μ.norm_avg_le f) 2).trans (μ.sq_avg_le _)

/-! ## Events -/

open scoped Classical

def mass (p : X → Prop) : ℝ := μ.avg (fun x => if p x then 1 else 0)

lemma mass_eq (p : X → Prop) [DecidablePred p] :
    μ.mass p = μ.avg (fun x => if p x then 1 else 0) :=
  μ.avg_congr fun x _ => by by_cases h : p x <;> simp [h]

lemma mass_nonneg (p : X → Prop) : 0 ≤ μ.mass p :=
  μ.avg_nonneg fun _ _ => by split <;> simp

lemma mass_le_one (p : X → Prop) : μ.mass p ≤ 1 :=
  μ.avg_le fun _ _ => by split <;> simp

lemma mass_mono {p q : X → Prop} (h : ∀ x ∈ μ.support, p x → q x) :
    μ.mass p ≤ μ.mass q :=
  μ.avg_mono fun x hx => by
    by_cases hp : p x
    · simp [hp,h x hx hp]
    · rw [ite_eq_right hp]; split <;> simp

lemma mass_pos (p : X → Prop) :
    0 < μ.mass p ↔ ∃ x ∈ μ.support, p x := by
  rw [mass, μ.avg_pos_iff (by intros; split <;> simp)]
  exact exists_congr fun _ => and_congr_right fun _ => by split <;> simp [*]

lemma mass_not (p : X → Prop) :
    μ.mass (fun x => ¬ p x) = 1 - μ.mass p := by
  unfold mass
  rw [eq_sub_iff_add_eq, ← avg_add]
  exact (μ.avg_congr (g := fun _ => (1 : ℝ)) (fun x _ => by by_cases h : p x <;> simp [h]))
    |>.trans (μ.avg_const _)

lemma mass_or (p q : X → Prop) :
    μ.mass (fun x => p x ∨ q x) ≤ μ.mass p + μ.mass q := by
  unfold mass
  rw [← avg_add]
  exact μ.avg_mono fun x _ => by
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp,hq]

lemma markov (p : X → Prop) (c : ℝ) {f : X → ℝ}
    (hf : ∀ x ∈ μ.support, 0 ≤ f x)
    (h : ∀ x ∈ μ.support, p x → c ≤ f x) : μ.mass p * c ≤ μ.avg f := by
  rw [mass, ← avg_mul_const]
  exact μ.avg_mono fun x hx => by
    split
    · rw [one_mul]
      exact h x hx ‹_›
    · rw [zero_mul]
      exact hf x hx

lemma avg_single [AddCommGroup E] [Module ℝ E] [DecidableEq X] (x : X) (c : E) :
    μ.avg (fun y => if y = x then c else 0) = μ.weight x • c := by
  by_cases hx : x ∈ μ.support
  · simp [avg, smul_ite, hx]
  · simp [avg, smul_ite, hx, μ.weight_eq_zero hx]

@[simp]
lemma mass_single (x : X) : μ.mass (fun y => y = x) = μ.weight x := by
  rw [mass_eq, avg_single, smul_eq_mul, mul_one]

lemma ext_avg {μ ν : Law X} (h : ∀ f : X → ℝ, μ.avg f = ν.avg f) : μ = ν :=
  ext fun x => by rw [← mass_single, ← mass_single]; apply h

/-! ## Constructors -/

def point (x : X) : Law X := StdSimplex.single x

instance [Nonempty X] : Nonempty (Law X) := ⟨point (Classical.arbitrary _)⟩

@[simp]
lemma support_point (x : X) : (point x).support = {x} :=
  StdSimplex.support_weights_eq_singleton.mpr rfl

def map (f : X → Y) : Law Y := μ.simplex.map f

def bind (ν : X → Law Y) : Law Y := (μ.map ν).simplex.join

def prod (ν : Law Y) : Law (X × Y) :=
  μ.bind fun x => ν.map (Prod.mk x)

section
variable [AddCommGroup E] [Module ℝ E]

lemma avg_simplex (f : X → E) : μ.avg f = μ.simplex.weights.sum fun x r => r • f x := rfl

@[simp]
lemma avg_point (x : X) (f : X → E) : (point x).avg f = f x := by
  simp [avg_simplex, simplex, point]

@[simp]
lemma avg_map (f : X → Y) (g : Y → E) :
    (μ.map f).avg g = μ.avg (fun x => g (f x)) := by
  simp [avg_simplex, simplex, map, Finsupp.sum_mapDomain_index, add_smul]

@[simp]
lemma avg_bind (ν : X → Law Y) (g : Y → E) :
    (μ.bind ν).avg g = μ.avg (fun x => (ν x).avg g) := by
  refine Eq.trans ?_ (μ.avg_map ν (fun σ => σ.avg g))
  simp [avg_simplex, simplex, bind, Finsupp.sum_sum_index,
    Finsupp.sum_smul_index, add_smul, Finsupp.smul_sum, mul_smul]
  rfl

@[simp]
lemma avg_prod (ν : Law Y) (f : X × Y → E) :
    (μ.prod ν).avg f = μ.avg (fun x => ν.avg (fun y => f (x,y))) := by simp [prod]

end

@[simp]
lemma mass_map (f : X → Y) (p : Y → Prop) :
    (μ.map f).mass p = μ.mass (fun x => p (f x)) := by simp [mass]

lemma mem_support_map (f : X → Y) (y : Y) :
    y ∈ (μ.map f).support ↔ ∃ x ∈ μ.support, f x = y := by
  rw [mem_support, ← mass_single, mass_map, mass_pos]

lemma weight_bind (ν : X → Law Y) (y : Y) :
    (μ.bind ν).weight y = μ.avg (fun x => (ν x).weight y) := by
  simp_rw [← mass_single, mass]
  rw [avg_bind]

lemma mem_support_bind (ν : X → Law Y) (y : Y) :
    y ∈ (μ.bind ν).support ↔ ∃ x ∈ μ.support, y ∈ (ν x).support := by
  rw [mem_support, weight_bind, avg_pos_iff]
  · simp_rw [mem_support]
  · exact fun _ _ => weight_nonneg _ _

lemma mem_support_prod (ν : Law Y) (z : X × Y) :
    z ∈ (μ.prod ν).support ↔ z.1 ∈ μ.support ∧ z.2 ∈ ν.support := by
  rcases z with ⟨x,y⟩
  simp [prod, mem_support_bind, mem_support_map]

section
variable (s : Finset X) (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (ht : ∑ x ∈ s, w x = 1)

def ofFinset : Law X :=
  let F := Finsupp.onFinset s (fun x => if x ∈ s then w x else 0) (by simp +contextual)
  ⟨F, fun x => by
    by_cases hx : x ∈ s
    · simpa [F,hx] using hw x hx
    · simp [F,hx], by
    rw [Finsupp.sum_of_support_subset _ (show F.support ⊆ s by
      intro x hx; simp [F] at hx; exact hx.1)]
    exact Eq.trans (sum_congr rfl fun x hx => by simp [F,hx]) ht
    simp⟩

lemma weight_ofFinset (x : X) [Decidable (x ∈ s)] :
    (ofFinset s w hw ht).weight x = if x ∈ s then w x else 0 := by
  by_cases h : x ∈ s <;> simp [weight, simplex, ofFinset, h]

lemma mem_support_ofFinset (x : X) :
    x ∈ (ofFinset s w hw ht).support ↔ x ∈ s ∧ 0 < w x := by
  rw [mem_support, weight_ofFinset]
  split <;> simp [*]

lemma avg_ofFinset [AddCommGroup E] [Module ℝ E] (f : X → E) :
    (ofFinset s w hw ht).avg f = ∑ x ∈ s, w x • f x := by
  rw [avg_eq_sum _ _ s (fun x hx => ((mem_support_ofFinset ..).mp hx).1)]
  exact sum_congr rfl fun x hx => by rw [weight_ofFinset, ite_eq_left hx]

end

def unif (s : Finset X) (hs : s.Nonempty) : Law X :=
  ofFinset s (fun _ => (s.card : ℝ)⁻¹) (by intros; positivity) (by simp [hs.card_pos.ne'])

@[simp]
lemma support_unif (s : Finset X) (hs : s.Nonempty) : (unif s hs).support = s := by
  ext
  simp [unif, mem_support_ofFinset, hs]

lemma avg_unif [AddCommGroup E] [Module ℝ E] (s : Finset X) (hs : s.Nonempty)
    (f : X → E) :
    (unif s hs).avg f = (s.card : ℝ)⁻¹ • ∑ x ∈ s, f x := by
  rw [unif, avg_ofFinset, smul_sum]

def uniform (X : Type*) [Fintype X] [Nonempty X] : Law X := unif univ univ_nonempty

@[simp]
lemma support_uniform [Fintype X] [Nonempty X] :
    (uniform X).support = univ := support_unif ..

lemma avg_uniform [Fintype X] [Nonempty X] [AddCommGroup E] [Module ℝ E] (f : X → E) :
    (uniform X).avg f = (Fintype.card X : ℝ)⁻¹ • ∑ x, f x :=
  avg_unif _ _ _

section
variable (p : X → Prop) (h : 0 < μ.mass p)

/-- Law conditioned on a positive probability event. -/
def cond : Law X :=
  ofFinset μ.support (fun x => (μ.mass p)⁻¹ * if p x then μ.weight x else 0)
    (fun x _ => mul_nonneg (inv_nonneg.mpr h.le)
      (by split <;> [exact μ.weight_nonneg x; exact le_rfl]))
    (by
      have : μ.mass p = ∑ x ∈ μ.support, if p x then μ.weight x else 0 := by
        simp [mass, avg, mul_ite]
      rw [← mul_sum, ← this, inv_mul_cancel₀ h.ne'])

lemma mem_support_cond (x : X) :
    x ∈ (μ.cond p h).support ↔ x ∈ μ.support ∧ p x := by
  rw [cond, mem_support_ofFinset]
  exact and_congr_right fun hx => by
    rw [mul_pos_iff_of_pos_left (inv_pos.mpr h)]
    split <;> simp [*, μ.weight_pos hx]

lemma avg_cond [DecidablePred p] [AddCommGroup E] [Module ℝ E] (f : X → E) :
    (μ.cond p h).avg f = (μ.mass p)⁻¹ • μ.avg (fun x => if p x then f x else 0) := by
  rw [cond, avg_ofFinset, avg, smul_sum]
  exact sum_congr rfl fun x _ => by by_cases hx : p x <;> simp [hx,mul_smul]

end

end Law
end OAI.NumberTheory.StrongArtin.Marked
