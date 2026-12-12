module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Product-formula means on ℂ

The places include archimedean embeddings and nonarchimedean absolute values, including ones
trivial on ℚ. The mean acts on all real-valued functions. Positivity is imposed on functions
dominated by sums of absolute logarithms and an archimedean term. Countable additivity is
unnecessary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

abbrev Arch := ℂ ≃ₐ[ℚ] ℂ

structure FinitePlace where
  abv : AbsoluteValue ℂ ℝ
  nonarch : IsNonarchimedean abv
  nontriv : ∃ x, 1 < abv x

inductive Place
  | arch (σ : Arch)
  | fin (v : FinitePlace)

namespace Place

def a : Place → ℝ
  | .arch _ => 1
  | .fin _ => 0

@[simp] lemma a_arch (σ : Arch) : (arch σ).a = 1 := rfl
@[simp] lemma a_fin (v : FinitePlace) : (fin v).a = 0 := rfl

lemma a_nonneg (v : Place) : 0 ≤ v.a := by cases v <;> simp

def abv : Place → AbsoluteValue ℂ ℝ
  | .arch σ => (IsAbsoluteValue.toAbsoluteValue norm).comp
      (f := σ.toAlgHom.toRingHom) σ.injective
  | .fin v => v.abv

@[simp] lemma abv_arch (σ : Arch) (x : ℂ) : (arch σ).abv x = ‖σ x‖ := rfl
@[simp] lemma abv_fin (v : FinitePlace) : (fin v).abv = v.abv := rfl

/-- Log size with value zero also used at zero. -/
def log (v : Place) (x : ℂ) : ℝ := Real.log (v.abv x)

variable (v : Place)

@[simp] lemma log_zero : v.log 0 = 0 := by simp [log]
@[simp] lemma log_one : v.log 1 = 0 := by simp [log]
@[simp] lemma log_neg (x : ℂ) : v.log (-x) = v.log x := by simp [log]
@[simp] lemma log_inv (x : ℂ) : v.log x⁻¹ = -v.log x := by simp [log]

lemma log_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.log (x * y) = v.log x + v.log y := by
  simp only [log, map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']

lemma log_pow (x : ℂ) (n : ℕ) : v.log (x ^ n) = n * v.log x := by
  simp [log, Real.log_pow]

lemma abv_le_exp_log (x : ℂ) : v.abv x ≤ Real.exp (v.log x) :=
  Real.le_exp_log _

lemma abv_le_exp_iff {x : ℂ} (hx : x ≠ 0) (r : ℝ) :
    v.abv x ≤ Real.exp r ↔ v.log x ≤ r :=
  (Real.log_le_iff_le_exp (v.abv.pos hx)).symm

end Place

/--
The order ideal of real-valued functions dominated in absolute value by
a finite linear combination of `a` (the indicator of infinity) and
absolute log sizes, pulled back along a given map to places.
-/
inductive LogBoundedOn {ι : Type*} (π : ι → Place) : (ι → ℝ) → Prop
  | a : LogBoundedOn π (fun i => (π i).a)
  | log (x : ℂ) : LogBoundedOn π (fun i => (π i).log x)
  | add {f g} : LogBoundedOn π f → LogBoundedOn π g → LogBoundedOn π (fun i => f i + g i)
  | const_mul (c : ℝ) {f} : LogBoundedOn π f → LogBoundedOn π (fun i => c * f i)
  | smaller {f g} : LogBoundedOn π g → (∀ i, |f i| ≤ |g i|) → LogBoundedOn π f

abbrev Light : (Place → ℝ) → Prop := LogBoundedOn id
abbrev ArchLogBounded : (Arch → ℝ) → Prop := LogBoundedOn Place.arch
abbrev FiniteLogBounded : (FinitePlace → ℝ) → Prop := LogBoundedOn Place.fin

namespace LogBoundedOn

variable {ι κ : Type*} {π : ι → Place} {f g : ι → ℝ}

lemma mono_abs (hg : LogBoundedOn π g) (h : ∀ i, |f i| ≤ g i) : LogBoundedOn π f :=
  hg.smaller fun i => (h i).trans (le_abs_self _)

lemma mono (hg : LogBoundedOn π g) (hn : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    LogBoundedOn π f := hg.mono_abs fun i => by rw [abs_of_nonneg (hn i)]; exact h i

lemma zero : LogBoundedOn π (fun _ => 0) := by simpa using (a (π := π)).const_mul 0

lemma neg (hf : LogBoundedOn π f) : LogBoundedOn π (fun i => - f i) := by
  simpa using hf.const_mul (-1)

lemma sub (hf : LogBoundedOn π f) (hg : LogBoundedOn π g) :
    LogBoundedOn π (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul_const (hf : LogBoundedOn π f) (c : ℝ) : LogBoundedOn π (fun i => f i * c) := by
  simpa only [mul_comm c] using hf.const_mul c

lemma div_const (hf : LogBoundedOn π f) (c : ℝ) : LogBoundedOn π (fun i => f i / c) := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

lemma abs (hf : LogBoundedOn π f) : LogBoundedOn π (fun i => |f i|) :=
  hf.smaller fun _ => le_of_eq (abs_abs _)

lemma sandwich {lo hi : ι → ℝ} (hlo : LogBoundedOn π lo) (hhi : LogBoundedOn π hi)
    (hl : ∀ i, lo i ≤ f i) (hu : ∀ i, f i ≤ hi i) : LogBoundedOn π f := by
  refine (hlo.abs.add hhi.abs).mono_abs fun i => abs_le'.mpr ⟨?_, ?_⟩
  · exact (hu i).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  · exact (neg_le_neg (hl i)).trans
      ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _)))

lemma max (hf : LogBoundedOn π f) (hg : LogBoundedOn π g) :
    LogBoundedOn π (fun i => max (f i) (g i)) :=
  hf.sandwich (hf.abs.add hg.abs) (fun _ => le_max_left ..)
    (fun _ => max_le
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))

lemma min (hf : LogBoundedOn π f) (hg : LogBoundedOn π g) :
    LogBoundedOn π (fun i => min (f i) (g i)) := by
  simpa only [neg_sup, neg_neg] using (hf.neg.max hg.neg).neg

lemma indicator (hf : LogBoundedOn π f) (s : Set ι) :
    LogBoundedOn π (s.indicator f) :=
  hf.smaller fun i => by by_cases h : i ∈ s <;> simp [h]

lemma sum {F : κ → ι → ℝ} (s : Finset κ) (h : ∀ k ∈ s, LogBoundedOn π (F k)) :
    LogBoundedOn π (fun i => ∑ k ∈ s, F k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (π := π))
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sup' {F : κ → ι → ℝ} {s : Finset κ} (hne : s.Nonempty)
    (h : ∀ k ∈ s, LogBoundedOn π (F k)) :
    LogBoundedOn π (fun i => s.sup' hne fun k => F k i) := by
  refine (sum s fun j hj => (h j hj).abs).mono_abs fun i => ?_
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_sup' hne (fun k => F k i)
  rw [e]
  exact Finset.single_le_sum (f := fun j => |F j i|) (fun _ _ => abs_nonneg _) hk

lemma comp (hf : LogBoundedOn π f) (g : κ → ι) :
    LogBoundedOn (fun k => π (g k)) (fun k => f (g k)) := by
  induction hf with
  | a => exact .a
  | log x => exact .log x
  | add _ _ i j => exact i.add j
  | const_mul c _ i => exact i.const_mul c
  | smaller _ h i => exact i.smaller (fun j => h (g j))

lemma exists_global (hf : LogBoundedOn π f) :
    ∃ g : Place → ℝ, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ i, |f i| ≤ g (π i) := by
  induction hf with
  | a => exact ⟨_, .a, Place.a_nonneg, fun _ => (abs_of_nonneg (Place.a_nonneg _)).le⟩
  | log x => exact ⟨_, (log x).abs, fun _ => abs_nonneg _, fun _ => le_rfl⟩
  | add _ _ ih jh =>
    obtain ⟨g,hg,gn,gle⟩ := ih
    obtain ⟨r,hr,rn,rle⟩ := jh
    exact ⟨_, hg.add hr, fun v => add_nonneg (gn v) (rn v),
      fun i => (abs_add_le ..).trans (add_le_add (gle i) (rle i))⟩
  | const_mul c _ ih =>
    obtain ⟨g,hg,gn,gle⟩ := ih
    exact ⟨_, hg.const_mul |c|, fun v => mul_nonneg (abs_nonneg c) (gn v),
      fun i => (abs_mul ..).le.trans (mul_le_mul_of_nonneg_left (gle i) (abs_nonneg c))⟩
  | smaller _ h ih =>
    obtain ⟨g,hg,gn,gle⟩ := ih
    exact ⟨g,hg,gn,fun i => (h i).trans (gle i)⟩

end LogBoundedOn

lemma Light.arch {f} (h : Light f) : ArchLogBounded (fun σ => f (.arch σ)) := h.comp _
lemma Light.fin {f} (h : Light f) : FiniteLogBounded (fun v => f (.fin v)) := h.comp _

lemma ArchLogBounded.const (r : ℝ) : ArchLogBounded (fun _ => r) := by
  have h : ArchLogBounded (fun _ => 1) := .a
  simpa only [mul_one] using h.const_mul r

lemma ArchLogBounded.bdd {f} (r : ℝ) (h : ∀ σ, |f σ| ≤ r) : ArchLogBounded f :=
  (ArchLogBounded.const r).mono_abs h

lemma light_iff (f : Place → ℝ) :
    Light f ↔ ArchLogBounded (fun σ => f (.arch σ)) ∧ FiniteLogBounded (fun v => f (.fin v)) := by
  refine ⟨fun h => ⟨h.arch,h.fin⟩, fun ⟨ha,hf⟩ => ?_⟩
  obtain ⟨g,hg,gn,gle⟩ := ha.exists_global
  obtain ⟨r,hr,rn,rle⟩ := hf.exists_global
  exact (hg.add hr).mono_abs fun
    | .arch σ => (gle σ).trans (le_add_of_nonneg_right (rn _))
    | .fin v => (rle v).trans (le_add_of_nonneg_left (gn _))

/-- Data of a product-formula mean. -/
structure Law where
  arch : (Arch → ℝ) →ₗ[ℝ] ℝ
  fin : (FinitePlace → ℝ) →ₗ[ℝ] ℝ
  arch_nonneg : ∀ {f}, ArchLogBounded f → (∀ σ, 0 ≤ f σ) → 0 ≤ arch f
  fin_nonneg : ∀ {f}, FiniteLogBounded f → (∀ v, 0 ≤ f v) → 0 ≤ fin f
  arch_one : arch (fun _ => 1) = 1
  prod (x : ℂ) :
    arch (fun σ => (Place.arch σ).log x) + fin (fun v => (Place.fin v).log x) = 0

section mean
variable {ι : Type*} (E : (ι → ℝ) →ₗ[ℝ] ℝ)
include E

lemma mean_add (f g : ι → ℝ) : E (fun i => f i + g i) = E f + E g := map_add E f g
lemma mean_sub (f g : ι → ℝ) : E (fun i => f i - g i) = E f - E g := map_sub E f g
lemma mean_neg (f : ι → ℝ) : E (fun i => -f i) = -E f := map_neg E f
lemma mean_zero : E (fun _ => 0) = 0 := map_zero E

lemma mean_const_mul (c : ℝ) (f : ι → ℝ) : E (fun i => c * f i) = c * E f :=
  E.map_smul c f

lemma mean_mul_const (f : ι → ℝ) (c : ℝ) : E (fun i => f i * c) = E f * c := by
  simp only [mul_comm _ c, mean_const_mul]

lemma mean_div_const (f : ι → ℝ) (c : ℝ) : E (fun i => f i / c) = E f / c := by
  simp only [div_eq_mul_inv, mean_mul_const]

lemma mean_sum {κ : Type*} (s : Finset κ) (f : κ → ι → ℝ) :
    E (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, E (f k) := by
  simp only [← Finset.sum_apply, map_sum]

end mean

namespace Law
variable (μ : Law)

def mean : (Place → ℝ) →ₗ[ℝ] ℝ :=
  μ.arch.comp (LinearMap.funLeft ℝ ℝ Place.arch) +
  μ.fin.comp (LinearMap.funLeft ℝ ℝ Place.fin)

lemma mean_apply (f : Place → ℝ) :
    μ.mean f = μ.arch (fun σ => f (.arch σ)) + μ.fin (fun v => f (.fin v)) := rfl

lemma arch_mono {f g} (hf : ArchLogBounded f) (hg : ArchLogBounded g) (h : ∀ σ, f σ ≤ g σ) :
    μ.arch f ≤ μ.arch g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.arch_nonneg (hg.sub hf) (fun σ => sub_nonneg.mpr (h σ))

lemma fin_mono {f g} (hf : FiniteLogBounded f) (hg : FiniteLogBounded g) (h : ∀ v, f v ≤ g v) :
    μ.fin f ≤ μ.fin g := by
  rw [← sub_nonneg, ← mean_sub]
  exact μ.fin_nonneg (hg.sub hf) (fun v => sub_nonneg.mpr (h v))

lemma mono {f g} (hf : Light f) (hg : Light g) (h : ∀ v, f v ≤ g v) :
    μ.mean f ≤ μ.mean g :=
  add_le_add (μ.arch_mono hf.arch hg.arch (fun _ => h _))
    (μ.fin_mono hf.fin hg.fin (fun _ => h _))

lemma nonneg {f} (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ μ.mean f :=
  add_nonneg (μ.arch_nonneg hf.arch (fun _ => h _))
    (μ.fin_nonneg hf.fin (fun _ => h _))

@[simp] lemma arch_const (c : ℝ) : μ.arch (fun _ => c) = c := by
  simpa [μ.arch_one] using mean_const_mul μ.arch c (fun _ => 1)

@[simp] lemma mean_a : μ.mean Place.a = 1 := by
  simp [mean_apply, mean_zero]

@[simp] lemma mean_log (x : ℂ) : μ.mean (fun v => v.log x) = 0 := μ.prod x

/-- Probability mass of an event among the archimedean places. -/
def mass (s : Set Arch) := μ.arch (s.indicator (fun _ => 1))

lemma mass_nonneg (s : Set Arch) : 0 ≤ μ.mass s :=
  μ.arch_nonneg ((ArchLogBounded.const _).indicator s)
    (fun σ => by by_cases h : σ ∈ s <;> simp [h])

lemma mass_mono {s t : Set Arch} (hst : s ⊆ t) : μ.mass s ≤ μ.mass t := by
  refine μ.arch_mono ((ArchLogBounded.const _).indicator s) ((ArchLogBounded.const _).indicator t) fun σ => ?_
  by_cases h : σ ∈ s
  · simp [h, hst h]
  · by_cases ht : σ ∈ t <;> simp [h, ht]

@[simp] lemma mass_univ : μ.mass Set.univ = 1 := by simp [mass]
lemma mass_le_one (s : Set Arch) : μ.mass s ≤ 1 :=
  (μ.mass_mono (Set.subset_univ _)).trans μ.mass_univ.le

/-- Scalar height. -/
def h (x : ℂ) := μ.mean (fun v => max (v.log x) 0)

lemma h_nonneg (x : ℂ) : 0 ≤ μ.h x :=
  μ.nonneg (.max (.log x) .zero) fun _ => le_max_right ..

end Law

/-- Flexibility in selection of the mean. -/
def Adjustable (good : Law → Prop) : Prop :=
  ∀ μ : Law, ∃ ν : Law, good ν ∧ ν.h = μ.h ∧
    ∀ (s : Set Arch) (t : Set ℂ), t.Finite →
      (∀ σ τ : Arch, (∀ x ∈ t, σ x = τ x) → σ ∈ s → τ ∈ s) →
      ν.mass s = μ.mass s

end OAI.NumberTheory.Transcendence.Schanuel.Places
