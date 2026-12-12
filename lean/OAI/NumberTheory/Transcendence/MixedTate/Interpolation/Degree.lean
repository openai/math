module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Spec
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Bounded-degree polynomial functions

Elementary API for the line-testing notion in Spec, including the fact that
taking a difference lowers the degree bound.

We work over ℂ as needed for arithmetic interpolation, although much of this
would work unchanged over any infinite field.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open Finset
variable {V W U Z ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z]
variable {d e : ℕ}

namespace DegreeLE

variable {f g : V → W}

/-! ## Closure properties -/

theorem congr (hf : DegreeLE d f) (h : ∀ x, f x = g x) : DegreeLE d g := funext h ▸ hf

theorem mono (hf : DegreeLE d f) (h : d ≤ e) : DegreeLE e f := by
  intro a b
  obtain ⟨c,hc⟩ := hf a b
  refine ⟨fun i => if i ≤ d then c i else 0, fun t => ?_⟩
  dsimp only
  rw [hc, ← sum_subset (range_mono (Nat.succ_le_succ h))]
  · exact sum_congr rfl (fun i hi => by rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))])
  · intro i _ hi
    rw [ite_eq_right (fun hi' => hi (mem_range.mpr (Nat.lt_succ_of_le hi'))), smul_zero]

theorem zero_iff : DegreeLE 0 f ↔ ∀ a b, f a = f b := by
  constructor
  · intro hf a b
    obtain ⟨c,h⟩ := hf b (a-b)
    simp at h
    simpa using (h 1).trans (h 0).symm
  · intro h a b
    exact ⟨fun _ => f 0, fun _ => by simpa using h _ 0⟩

theorem const (c : W) : DegreeLE d (fun _ : V => c) :=
  mono (zero_iff.mpr fun _ _ => rfl) (Nat.zero_le d)

theorem one_iff : DegreeLE 1 f ↔
    ∀ a b, ∃ v, ∀ t : ℂ, f (a + t • b) = f a + t • v := by
  constructor
  · intro hf a b
    obtain ⟨c,h⟩ := hf a b
    simp [sum_range_succ] at h
    exact ⟨c 1, fun t => by rw [h, show f a = c 0 from by simpa using h 0]⟩
  · intro h a b
    obtain ⟨v,hv⟩ := h a b
    exact ⟨fun i => if i = 0 then f a else v, fun t => by simp [sum_range_succ, hv]⟩

theorem id : DegreeLE 1 (fun x : V => x) := one_iff.mpr fun _ b => ⟨b, fun _ => rfl⟩

/-- Precompose with a degree ≤1 function. -/
theorem pre (hf : DegreeLE d f) {h : U → V} (hh : DegreeLE 1 h) :
    DegreeLE d (fun x => f (h x)) := by
  intro a b
  obtain ⟨v,hv⟩ := one_iff.mp hh a b
  simpa only [hv] using hf (h a) v

theorem post (hf : DegreeLE d f) (L : W →ₗ[ℂ] U) :
    DegreeLE d (fun x => L (f x)) := by
  intro a b
  obtain ⟨c,h⟩ := hf a b
  exact ⟨fun i => L (c i), fun t => by simp only [h, map_sum, map_smul]⟩

theorem linear (L : V →ₗ[ℂ] W) : DegreeLE 1 L := id.post L

theorem const_smul (hf : DegreeLE d f) (c : ℂ) : DegreeLE d (fun x => c • f x) :=
  hf.post (c • LinearMap.id)

theorem neg (hf : DegreeLE d f) : DegreeLE d (fun x => -f x) :=
  hf.post (-LinearMap.id)

theorem prodMk (hf : DegreeLE d f) {g : V → U} (hg : DegreeLE d g) :
    DegreeLE d (fun x => (f x, g x)) := by
  intro a b
  obtain ⟨c,h⟩ := hf a b
  obtain ⟨c',h'⟩ := hg a b
  exact ⟨fun i => (c i, c' i), fun t => by ext <;> simp [h,h',Prod.fst_sum,Prod.snd_sum]⟩

theorem fst : DegreeLE 1 (fun x : V × W => x.1) := linear (LinearMap.fst ℂ V W)

theorem snd : DegreeLE 1 (fun x : V × W => x.2) := linear (LinearMap.snd ℂ V W)

theorem add (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (fun x => f x + g x) :=
  (hf.prodMk hg).post (LinearMap.fst .. + LinearMap.snd ..)

theorem sub (hf : DegreeLE d f) (hg : DegreeLE d g) :
    DegreeLE d (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {s : Finset ι} {p : ι → V → W}
    (h : ∀ i ∈ s, DegreeLE d (p i)) : DegreeLE d (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun _ hj => h _ (mem_insert_of_mem hj)))

section
variable {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]

theorem pi {p : V → (i : ι) → M i}
    (h : ∀ i, DegreeLE d (fun x => p x i)) : DegreeLE d p := by
  intro a b
  choose c hc using fun i => h i a b
  exact ⟨fun n i => c i n, fun t => funext fun i => by simpa using hc i t⟩

theorem proj (i : ι) : DegreeLE 1 (fun x : (i : ι) → M i => x i) :=
  one_iff.mpr (fun _ b => ⟨b i, fun _ => rfl⟩)

end

theorem bilinear (B : W →ₗ[ℂ] U →ₗ[ℂ] Z)
    (hf : DegreeLE d f) {g : V → U} (hg : DegreeLE e g) :
    DegreeLE (d+e) (fun x => B (f x) (g x)) := by
  intro a b
  obtain ⟨c,h⟩ := hf a b
  obtain ⟨c',h'⟩ := hg a b
  refine ⟨fun n => ∑ i ∈ range (d+1), ∑ j ∈ range (e+1),
    if n = i+j then B (c i) (c' j) else 0, fun t => ?_⟩
  dsimp only
  rw [h,h',map_sum B,LinearMap.sum_apply]
  simp only [map_sum, smul_sum]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := range (d+e+1))]
  refine sum_congr rfl fun j hj => ?_
  have hij : i+j ∈ range (d+e+1) := by simp only [mem_range] at *; omega
  rw [map_smul B,LinearMap.smul_apply,map_smul]
  simp only [smul_ite, smul_zero, sum_ite_eq', ite_eq_left hij, pow_add, mul_smul]

theorem smul {p : V → ℂ} (hp : DegreeLE d p) (hf : DegreeLE e f) :
    DegreeLE (d+e) (fun x => p x • f x) :=
  bilinear (LinearMap.lsmul ℂ W) hp hf

section
variable {A : Type*} [Ring A] [Algebra ℂ A] {p q : V → A}

theorem mul (hp : DegreeLE d p) (hq : DegreeLE e q) :
    DegreeLE (d+e) (fun x => p x * q x) :=
  bilinear (LinearMap.mul ℂ A) hp hq

theorem pow (hp : DegreeLE d p) (k : ℕ) :
    DegreeLE (d*k) (fun x => p x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ _ ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul hp

end

/-! ## Interpolation of line coefficients -/

open Polynomial in
theorem recover [DecidableEq ι] (s : Finset ι) (v : ι → ℂ)
    (hv : Set.InjOn v s) (hs : d < #s) (c : ℕ → W)
    {n : ℕ} (hn : n ≤ d) :
    ∑ j ∈ s, (Lagrange.basis s v j).coeff n •
      (∑ i ∈ range (d+1), (v j)^i • c i) = c n := by
  simp only [smul_sum,smul_smul]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range (d+1), (if n = i then 1 else 0 : ℂ) • c i := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i < #s := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hs
      have hd : (X^i : ℂ[X]).degree < #s := by rw [degree_X_pow]; exact_mod_cast hi'
      rw [← coeff_X_pow, Lagrange.eq_interpolate hv hd, Lagrange.interpolate_apply,
        finsetSum_coeff, sum_smul]
      simp only [eval_pow, eval_X, coeff_C_mul]
      simp only [mul_comm]
    _ = _ := by simp [ite_smul, Nat.lt_succ_of_le hn]

theorem line_zero (hf : DegreeLE d f) (a b : V) (s : Finset ι) (v : ι → ℂ)
    (hv : Set.InjOn v s) (hs : d < #s) (h : ∀ i ∈ s, f (a + v i • b) = 0)
    (t : ℂ) : f (a + t • b) = 0 := by
  classical
  obtain ⟨c,hc⟩ := hf a b
  rw [hc]
  refine sum_eq_zero fun i hi => ?_
  rw [← recover s v hv hs c (Nat.le_of_lt_succ (mem_range.mp hi)), sum_eq_zero, smul_zero]
  intro j hj
  rw [← hc, h j hj, smul_zero]

theorem line_zero_pos_nat (hf : DegreeLE d f) (a b : V)
    (h : ∀ n : ℕ, f (a + (↑(n+1) : ℂ) • b) = 0)
    (t : ℂ) : f (a + t • b) = 0 :=
  hf.line_zero a b (range (d+1)) (fun n => ↑(n+1))
    (by intro i _ j _; simp) (by simp) (fun n _ => h n) t

/-- Line coefficient (for `i ≤ d`), by interpolation. -/
def lineCoeff (d : ℕ) (f : V → W) (i : ℕ) (a b : V) : W :=
  ∑ j ∈ range (d+1),
    (Lagrange.basis (range (d+1)) (Nat.cast : ℕ → ℂ) j).coeff i •
      f (a + (j : ℂ) • b)

theorem line (hf : DegreeLE d f) (a b : V) (t : ℂ) :
    f (a + t • b) = ∑ i ∈ range (d+1), t^i • lineCoeff d f i a b := by
  obtain ⟨c,hc⟩ := hf a b
  rw [hc]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  simp_rw [lineCoeff, hc]
  exact (recover _ _ Nat.cast_injective.injOn (by simp) c
    (Nat.le_of_lt_succ (mem_range.mp hi))).symm

theorem degree_lineCoeff (hf : DegreeLE d f) (i : ℕ) :
    DegreeLE d (fun x : V × V => lineCoeff d f i x.1 x.2) :=
  sum fun _ _ => (hf.pre (fst.add (snd.const_smul _))).const_smul _

def top (d : ℕ) (f : V → W) (b : V) : W :=
  lineCoeff d f d 0 b

theorem degree_top (hf : DegreeLE d f) : DegreeLE d (top d f) :=
  (hf.degree_lineCoeff d).pre ((const 0).prodMk id)

theorem lineCoeff_eq_top (hf : DegreeLE d f) (a b : V) :
    lineCoeff d f d a b = top d f b := by
  -- Reverse line polynomials; the identity for t ≠ 0 extends to t = 0.
  let g (t : ℂ) (u v : V) :=
    ∑ i ∈ range (d+1), t^(d-i) • lineCoeff d f i u v
  have hg (t : ℂ) (ht : t ≠ 0) (u v : V) :
      t^d • f (u + t⁻¹ • v) = g t u v := by
    rw [hf.line, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [smul_smul, inv_pow, ← pow_sub₀ _ ht]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  have hz (u v : V) : g 0 u v = lineCoeff d f d u v := by
    unfold g
    rw [sum_range_succ, sum_eq_zero]
    · simp
    · intro i hi
      rw [zero_pow (Nat.sub_pos_of_lt (mem_range.mp hi)).ne', zero_smul]
  have dg : {u v : ℂ → V} → DegreeLE 1 u → DegreeLE 1 v →
      DegreeLE (d+d) (fun t => g t (u t) (v t)) :=
    fun hu hv => sum fun i _ =>
      ((id.pow _).smul ((hf.degree_lineCoeff i).pre (hu.prodMk hv))).mono (by omega)
  have h : DegreeLE (d+d) (fun t => g t a b - g t 0 (t • a + b)) :=
    (dg (const a) (const b)).sub
      (dg (const 0) ((id.smul (const (d:=0) a)).add (const b)))
  have hz' (t : ℂ) (ht : t ≠ 0) : g t a b - g t 0 (t • a + b) = 0 := by
    rw [← hg t ht, ← hg t ht, smul_add, inv_smul_smul₀ ht, zero_add, sub_self]
  simpa [hz, top, sub_eq_zero] using h.line_zero_pos_nat 0 1
    (fun n => hz' _ (by rw [zero_add, smul_eq_mul, mul_one]; exact_mod_cast Nat.succ_ne_zero n)) 0

theorem lower (hf : DegreeLE (d+1) f) (h : ∀ b, top (d+1) f b = 0) :
    DegreeLE d f := by
  intro a b
  refine ⟨fun i => lineCoeff (d+1) f i a b, fun t => ?_⟩
  rw [hf.line, sum_range_succ, hf.lineCoeff_eq_top, h, smul_zero, add_zero]

theorem diff (hf : DegreeLE (d+1) f) (x y : V) :
    DegreeLE d (fun v => f (x + v) - f (y + v)) := by
  intro a b
  refine ⟨fun i => lineCoeff (d+1) f i (x+a) b - lineCoeff (d+1) f i (y+a) b, fun t => ?_⟩
  dsimp only
  rw [← add_assoc, ← add_assoc y, hf.line, hf.line, ← sum_sub_distrib]
  simp_rw [← smul_sub]
  rw [sum_range_succ, hf.lineCoeff_eq_top, hf.lineCoeff_eq_top, sub_self, smul_zero, add_zero]

theorem top_zero_of_line_zero (hf : DegreeLE d f) {a b : V}
    (h : ∀ t : ℂ, f (a + t • b) = 0) :
    top d f b = 0 := by
  rw [← hf.lineCoeff_eq_top a]
  simp [lineCoeff, h]

theorem eq_of_top_zero (hf : DegreeLE 0 f) (h : ∀ b, top 0 f b = 0)
    (a : V) : f a = 0 := by
  simpa [hf.lineCoeff_eq_top, h] using hf.line a 0 0

theorem one_line (hf : DegreeLE 1 f) (a b : V) (t : ℂ) :
    f (a + t • b) = f a + t • (f b - f 0) := by
  have h0 (x y : V) : lineCoeff 1 f 0 x y = f x := by
    simpa [sum_range_succ] using (hf.line x y 0).symm
  have h1 (x y : V) (u : ℂ) : f (x + u • y) = f x + u • top 1 f y := by
    simpa [sum_range_succ,h0,hf.lineCoeff_eq_top] using hf.line x y u
  have ht : f b - f 0 = top 1 f b := by
    rw [sub_eq_iff_eq_add, add_comm]
    simpa using h1 0 b 1
  rw [ht,h1]

/-- Extend a zero set along additive directions. -/
theorem extend_zero (hf : DegreeLE d f) {s r : Set V}
    (hr : ∀ a ∈ r, f a = 0)
    (hs : ∀ a ∈ r, ∀ b ∈ s, a + b ∈ r)
    (a : V) (ha : a ∈ r) (b : V) (hb : b ∈ Submodule.span ℂ s) :
    f (a + b) = 0 := by
  let Good (v : V) := ∀ x ∈ r, f (x + v) = 0
  have hz : Good 0 := fun x hx => by rw [add_zero]; exact hr x hx
  suffices h : ∀ v, Good v → ∀ t : ℂ, Good (v + t • b) by
    simpa using h 0 hz 1 a ha
  induction hb using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro v hv t
    simpa only [smul_add, ← add_assoc] using hy _ (hx v hv t) t
  | smul u x _ hx =>
    intro v hv t
    simpa only [smul_smul] using hx v hv (t*u)
  | mem y hy =>
    intro v hv t x hx
    rw [← add_assoc]
    apply hf.line_zero_pos_nat
    have h (n : ℕ) : x + n • y ∈ r := by
      induction n with
      | zero => simpa
      | succ _ ih => rw [succ_nsmul, ← add_assoc]; exact hs _ ih _ hy
    intro n
    rw [Nat.cast_smul_eq_nsmul, add_right_comm]
    exact hv _ (h _)

/-! ## Finite-variable restrictions and interpolation -/

open MvPolynomial

/-- Representation on a finite-dimensional family by a multivariate polynomial.
We include a crude bound to obtain a finite-dimensional space. -/
theorem exists_mv {p : V → ℂ} (hp : DegreeLE d p) (s : Finset ι) (v : ι → V) :
    ∃ P : MvPolynomial ι ℂ, P.totalDegree ≤ d * #s ∧
      ∀ a : ι → ℂ, p (∑ i ∈ s, a i • v i) = aeval a P := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨C (p 0), by simp, by simp⟩
  | @insert i s hi ih =>
    choose P hd he using fun j =>
      ih ((hp.degree_lineCoeff j).pre (id.prodMk (const (v i))))
    refine ⟨∑ j ∈ range (d+1), X i ^ j * P j, totalDegree_finsetSum_le ?_, fun a => ?_⟩
    · intro j hj
      apply (totalDegree_mul ..).trans
      rw [totalDegree_X_pow, card_insert_of_notMem hi, Nat.mul_succ, add_comm _ d]
      exact Nat.add_le_add (Nat.le_of_lt_succ (mem_range.mp hj)) (hd j)
    · rw [sum_insert hi, add_comm, hp.line, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [he j, smul_eq_mul, map_mul, map_pow, aeval_X]

/-- A finite determining set from any algebraically independent family. Indeed
all evaluations can be written as linear combinations with continuous weights. -/
theorem interpolating_set {I : Type*} [Finite ι] (d : ℕ)
    (g : I → ι → ℂ)
    (hg : AlgebraicIndependent ℂ (fun i x => g x i)) :
    ∃ (s : Finset I) (w : s → (ι → ℂ) → ℂ),
      (∀ j, Continuous (w j)) ∧
      ∀ p : (ι → ℂ) → ℂ, DegreeLE d p → ∀ x, p x = ∑ j, p (g j.val) * w j x := by
  classical
  let := Fintype.ofFinite ι
  let M := restrictTotalDegree ι ℂ (d * Fintype.card ι)
  let e (x : ι → ℂ) : M →ₗ[ℂ] ℂ :=
    (aeval x).toLinearMap.comp M.subtype
  have : WellFoundedLT (Submodule ℂ M) := Submodule.finrank_strictMono.wellFoundedLT
  obtain ⟨s, hs⟩ := exists_inf_le (fun j => (e (g j)).ker)
  let E : M →ₗ[ℂ] (s → ℂ) := LinearMap.pi fun j => e (g j.val)
  have hE : E.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun P h => Subtype.ext (hg ?_)
    rw [Submodule.coe_zero, map_zero]
    funext j
    have h1 : P ∈ (e (g j)).ker :=
      hs j (Submodule.mem_finsetInf.mpr (fun i hi => congrFun h ⟨i,hi⟩))
    exact (comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) j) P.1).trans h1
  obtain ⟨L,hL⟩ := E.exists_leftInverse_of_injective hE
  refine ⟨s, fun j x => e x (L (Pi.single j 1)), ?_, ?_⟩
  · intro j
    change Continuous (fun x => aeval x _)
    simp_rw [aeval_eq_eval]
    exact MvPolynomial.continuous_eval _
  · intro p hp x
    obtain ⟨P,hP,h⟩ := hp.exists_mv univ (fun i => Pi.single i 1)
    let q : M := ⟨P, (mem_restrictTotalDegree ..).mpr (by simpa using hP)⟩
    have pq (a) : p a = e a q := by
      change p a = aeval a P
      simpa only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single] using h a
    calc p x
      _ = e x q := pq x
      _ = e x (L (E q)) := congrArg _ (LinearMap.congr_fun hL q).symm
      _ = _ := by
        rw [← univ_sum_single (E q), map_sum, map_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [pq, ← smul_eq_mul, ← map_smul, ← map_smul, ← Pi.single_smul,
          smul_eq_mul, mul_one]
        rfl

open Filter Topology

/-- Uniform continuity control at each point via the determining set. -/
theorem norming_set {I : Type*} [Finite ι] (d : ℕ)
    (g : I → ι → ℂ)
    (hg : AlgebraicIndependent ℂ (fun i x => g x i)) :
    ∃ s : Finset I,
      (∀ p : (ι → ℂ) → ℂ, DegreeLE d p → (∀ j ∈ s, p (g j) = 0) → ∀ x, p x = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ x,
      ∀ᶠ y in 𝓝 x,
      ∀ p : (ι → ℂ) → ℂ, DegreeLE d p →
      ∀ M : ℝ, 0 ≤ M → (∀ j ∈ s, ‖p (g j)‖ ≤ M) → ‖p x - p y‖ ≤ ε * M := by
  obtain ⟨s,w,c,h⟩ := interpolating_set d g hg
  refine ⟨s, ?_, ?_⟩
  · intro p hp hp0 x
    rw [h p hp x, sum_eq_zero]
    intro j _
    rw [hp0 j.val j.property, zero_mul]
  · intro ε hε x
    let δ y := ∑ j : s, ‖w j x - w j y‖
    have hδ : Continuous δ :=
      continuous_finsetSum _ fun j _ => (continuous_const.sub (c j)).norm
    have hx : δ x < ε := by simpa [δ]
    filter_upwards [hδ.continuousAt.eventually (gt_mem_nhds hx)] with y hy p hp M hM hm
    apply le_trans _ (mul_le_mul_of_nonneg_right hy.le hM)
    rw [h p hp x, h p hp y, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    unfold δ
    rw [mul_comm _ M, mul_sum]
    refine norm_sum_le_of_le _ (fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hm j.val j.property) (norm_nonneg _)


end DegreeLE

end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
