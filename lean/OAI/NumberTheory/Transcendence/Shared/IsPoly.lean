module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
/-!
# Continuous polynomial functions

`IsPoly` abbreviates Mathlib's `CPolynomialOn` on the whole space. This file
registers it with `fun_prop` and supplies basic API, including matrix expressions
(`Matrix.Norms.Elementwise`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

variable (𝕜) in
/-- Everywhere polynomial locally. -/
@[fun_prop] def IsPoly (f : E → F) : Prop := CPolynomialOn 𝕜 f Set.univ

namespace IsPoly

variable {f : E → F}

lemma cpolynomialAt (hf : IsPoly 𝕜 f) (x : E) : CPolynomialAt 𝕜 f x :=
  hf x (Set.mem_univ x)

lemma analyticAt (hf : IsPoly 𝕜 f) (x : E) : AnalyticAt 𝕜 f x :=
  (hf.cpolynomialAt x).analyticAt

lemma continuous (hf : IsPoly 𝕜 f) : Continuous f := CPolynomialOn.continuous hf

lemma differentiable (hf : IsPoly 𝕜 f) : Differentiable 𝕜 f :=
  fun x => (hf.analyticAt x).differentiableAt

lemma fderiv (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (_root_.fderiv 𝕜 f) :=
  CPolynomialOn.fderiv hf

lemma congr {g : E → F} (hf : IsPoly 𝕜 f) (h : ∀ x, f x = g x) : IsPoly 𝕜 g :=
  funext h ▸ hf

@[fun_prop]
lemma const {c : F} : IsPoly 𝕜 (fun _ : E => c) := CPolynomialOn_const

@[fun_prop]
lemma clm (L : E →L[𝕜] F) : IsPoly 𝕜 L := L.cpolynomialOn _

@[fun_prop]
lemma id : IsPoly 𝕜 (fun x : E => x) := clm (.id 𝕜 E)

@[fun_prop]
lemma comp {f : F → G} {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f (g x)) :=
  CPolynomialOn.comp hf hg fun _ _ => Set.mem_univ _

@[fun_prop]
lemma add {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x + g x) := CPolynomialOn.add hf hg

@[fun_prop]
lemma sub {g : E → F} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x - g x) := CPolynomialOn.sub hf hg

@[fun_prop]
lemma neg (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (fun x => -f x) :=
  (const.sub hf).congr fun _ => zero_sub _

@[fun_prop]
lemma sum {ι : Type*} {s : Finset ι} {f : ι → E → F} (hf : ∀ i ∈ s, IsPoly 𝕜 (f i)) :
    IsPoly 𝕜 (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

@[fun_prop]
lemma fst {f : E → F × G} (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (fun x => (f x).1) :=
  (clm (.fst 𝕜 F G)).comp hf

@[fun_prop]
lemma snd {f : E → F × G} (hf : IsPoly 𝕜 f) : IsPoly 𝕜 (fun x => (f x).2) :=
  (clm (.snd 𝕜 F G)).comp hf

@[fun_prop]
lemma prodMk {g : E → G} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => (f x, g x)) := by
  refine (((clm (.inl 𝕜 F G)).comp hf).add ((clm (.inr 𝕜 F G)).comp hg)).congr ?_
  intro x
  exact Prod.ext (add_zero _) (zero_add _)

section

variable {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]

@[fun_prop]
lemma eval (i : ι) : IsPoly 𝕜 (fun x : ∀ i, G i => x i) :=
  clm (𝕜 := 𝕜) (.proj (φ := G) i)

lemma apply {f : E → ∀ i, G i} (hf : IsPoly 𝕜 f) (i : ι) :
    IsPoly 𝕜 (fun x => f x i) := (eval i).comp hf

@[fun_prop]
lemma pi {f : E → ∀ i, G i} (hf : ∀ i, IsPoly 𝕜 (fun x => f x i)) :
    IsPoly 𝕜 (fun x i => f x i) := by
  classical
  refine (sum (s := Finset.univ) (fun i _ => (clm (.single 𝕜 G i)).comp (hf i))).congr ?_
  intro x
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · simp

lemma pi_iff {f : E → ∀ i, G i} : IsPoly 𝕜 f ↔ ∀ i, IsPoly 𝕜 (fun x => f x i) :=
  ⟨apply, pi⟩

end

lemma bilin_map (L : E →L[𝕜] F →L[𝕜] G) :
    IsPoly 𝕜 (fun x : E × F => L x.1 x.2) := by
  intro x hx
  refine ⟨_, 3, _, L.hasFPowerSeriesOnBall_bilinear x, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  exact L.fpowerSeriesBilinear_apply_add_three x k

lemma bilin (L : F →L[𝕜] G →L[𝕜] H) {g : E → G} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => L (f x) (g x)) :=
  (bilin_map L).comp (hf.prodMk hg)

@[fun_prop]
lemma clm_apply {g : E → F →L[𝕜] G} (hg : IsPoly 𝕜 g) (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => g x (f x)) :=
  bilin (ContinuousLinearMap.id 𝕜 (F →L[𝕜] G)) hg hf

@[fun_prop]
lemma cmm {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]
    (L : ContinuousMultilinearMap 𝕜 A F) :
    IsPoly 𝕜 L := L.cpolynomialOn

@[fun_prop]
lemma cle (L : E ≃L[𝕜] F) : IsPoly 𝕜 L :=
  clm L.toContinuousLinearMap

@[fun_prop]
lemma linearMap [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] (L : E →ₗ[𝕜] F) :
    IsPoly 𝕜 L := clm L.toContinuousLinearMap

@[fun_prop]
lemma linearEquiv [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] (L : E ≃ₗ[𝕜] F) :
    IsPoly 𝕜 L := linearMap L.toLinearMap

@[fun_prop]
lemma smul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    [Module A F] [IsBoundedSMul A F] [IsScalarTower 𝕜 A F]
    {s : E → A} (hs : IsPoly 𝕜 s) (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => s x • f x) :=
  bilin (ContinuousLinearMap.lsmul 𝕜 A (E := F)) hs hf

@[fun_prop]
lemma star [StarRing 𝕜] [TrivialStar 𝕜]
    [StarAddMonoid F] [StarModule 𝕜 F] [ContinuousStar F] (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => star (f x)) :=
  (cle (starL' 𝕜)).comp hf

@[fun_prop]
lemma mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f g : E → A} (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x * g x) :=
  bilin (ContinuousLinearMap.mul 𝕜 A) hf hg

@[fun_prop]
lemma pow {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
    {f : E → A} (hf : IsPoly 𝕜 f) (n : ℕ) :
    IsPoly 𝕜 (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

@[fun_prop]
lemma prod {ι A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {s : Finset ι} {f : ι → E → A} (hf : ∀ i ∈ s, IsPoly 𝕜 (f i)) :
    IsPoly 𝕜 (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact mul (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

@[fun_prop]
lemma div_const {A : Type*} [NormedField A] [NormedAlgebra 𝕜 A]
    {f : E → A} (hf : IsPoly 𝕜 f) (c : A) :
    IsPoly 𝕜 (fun x => f x / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul const

@[fun_prop]
lemma complex_re : IsPoly ℝ Complex.re := clm Complex.reCLM

@[fun_prop]
lemma complex_im : IsPoly ℝ Complex.im := clm Complex.imCLM

@[fun_prop]
lemma complex_ofReal : IsPoly ℝ Complex.ofReal := clm Complex.ofRealCLM

@[fun_prop]
lemma complex_conj : IsPoly ℝ (starRingEnd ℂ) := star id

section Matrix

open Matrix
open scoped Matrix.Norms.Elementwise

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

lemma matrix_iff {f : E → Matrix m n F} :
    IsPoly 𝕜 f ↔ ∀ i j, IsPoly 𝕜 (fun x => f x i j) :=
  (pi_iff (f := f)).trans (forall_congr' fun _ => pi_iff)

lemma entry {f : E → Matrix m n F} (hf : IsPoly 𝕜 f) (i : m) (j : n) :
    IsPoly 𝕜 (fun x => f x i j) := matrix_iff.mp hf i j

@[fun_prop]
lemma matrix_of : IsPoly 𝕜 (fun x : m → n → F => Matrix.of x) :=
  id

@[fun_prop]
lemma transpose : IsPoly 𝕜 (fun x : Matrix m n F => xᵀ) :=
  matrix_iff.mpr fun i j => entry id j i

@[fun_prop]
lemma submatrix {q : Type*} [Fintype q] (i : p → m) (j : q → n) :
    IsPoly 𝕜 (fun x : Matrix m n F => x.submatrix i j) :=
  matrix_iff.mpr fun a b => entry id (i a) (j b)

@[fun_prop]
lemma matrix_map {g : F → G} (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x : Matrix m n F => x.map g) :=
  matrix_iff.mpr fun i j => hg.comp (entry id i j)

@[fun_prop]
lemma trace : IsPoly 𝕜 (fun x : Matrix n n F => x.trace) :=
  sum fun i _ => entry id i i

@[fun_prop]
lemma conjTranspose [StarRing 𝕜] [TrivialStar 𝕜]
    [StarAddMonoid F] [StarModule 𝕜 F] [ContinuousStar F] :
    IsPoly 𝕜 (fun x : Matrix m n F => xᴴ) :=
  matrix_iff.mpr fun i j => star (entry id j i)

@[fun_prop]
lemma diagonal [DecidableEq n] : IsPoly 𝕜 (fun x : n → F => diagonal x) := by
  refine matrix_iff.mpr fun i j => ?_
  simp only [diagonal_apply]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact eval i
  · simp only [ite_eq_right h]
    exact const

variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

@[fun_prop]
lemma dotProduct {u v : E → n → A} (hu : IsPoly 𝕜 u) (hv : IsPoly 𝕜 v) :
    IsPoly 𝕜 (fun x => u x ⬝ᵥ v x) :=
  sum fun i _ => mul (hu.apply i) (hv.apply i)

@[fun_prop]
lemma matrix_mul {f : E → Matrix m n A} {g : E → Matrix n p A}
    (hf : IsPoly 𝕜 f) (hg : IsPoly 𝕜 g) :
    IsPoly 𝕜 (fun x => f x * g x) :=
  matrix_iff.mpr fun i j => sum fun k _ => mul (hf.entry i k) (hg.entry k j)

@[fun_prop]
lemma matrix_pow [DecidableEq n] {f : E → Matrix n n A} (hf : IsPoly 𝕜 f)
    (k : ℕ) : IsPoly 𝕜 (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const
  | succ k ih => simp only [pow_succ]; exact matrix_mul ih hf

@[fun_prop]
lemma mulVec {f : E → Matrix m n A} {u : E → n → A}
    (hf : IsPoly 𝕜 f) (hu : IsPoly 𝕜 u) :
    IsPoly 𝕜 (fun x => f x *ᵥ u x) :=
  pi_iff.mpr fun i => sum fun k _ => mul (hf.entry i k) (hu.apply k)

@[fun_prop]
lemma vecMul {u : E → m → A} {f : E → Matrix m n A}
    (hu : IsPoly 𝕜 u) (hf : IsPoly 𝕜 f) :
    IsPoly 𝕜 (fun x => u x ᵥ* f x) :=
  pi_iff.mpr fun i => sum fun k _ => mul (hu.apply k) (hf.entry k i)

@[fun_prop]
lemma vecMulVec {u : E → m → A} {v : E → n → A}
    (hu : IsPoly 𝕜 u) (hv : IsPoly 𝕜 v) :
    IsPoly 𝕜 (fun x => vecMulVec (u x) (v x)) :=
  matrix_iff.mpr fun i j => mul (hu.apply i) (hv.apply j)

@[fun_prop]
lemma det [DecidableEq n] {B : Type*} [NormedCommRing B] [NormedAlgebra 𝕜 B] :
    IsPoly 𝕜 (fun x : Matrix n n B => x.det) := by
  simp only [det_apply']
  exact sum fun σ _ => mul const (prod fun i _ => entry id (σ i) i)

end Matrix

@[fun_prop]
lemma sub_val {S : Submodule 𝕜 F} : IsPoly 𝕜 (fun x : S => (x : F)) :=
  clm S.subtypeL

@[fun_prop]
lemma sub_mk [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] {S : Submodule 𝕜 F}
    (hf : IsPoly 𝕜 f) (hf' : ∀ x, f x ∈ S) :
    IsPoly 𝕜 (fun x => (⟨f x, hf' x⟩ : S)) := by
  obtain ⟨P, hP⟩ := (LinearMap.id (M := S) (R := 𝕜)).exists_extend
  exact ((linearMap P).comp hf).congr fun x => DFunLike.congr_fun hP ⟨_, hf' x⟩

lemma of_linearMap_comp [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    (h : ∀ L : F →ₗ[𝕜] 𝕜, IsPoly 𝕜 (fun x => L (f x))) :
    IsPoly 𝕜 f := by
  let b := Module.finBasis 𝕜 F
  refine (sum (s := Finset.univ)
    (fun i _ => smul (h (b.coord i)) (const (c := b i)))).congr ?_
  exact fun x => b.sum_repr (f x)

lemma partialSum (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) :
    IsPoly 𝕜 (p.partialSum n) :=
  sum fun i _ => (cmm (p i)).comp (pi fun _ => id)

variable [PreconnectedSpace E]

open Filter Topology

lemma eq_partialSum (hf : IsPoly 𝕜 f) :
    ∃ (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ), f = p.partialSum n := by
  obtain ⟨p, n, r, h⟩ := hf.cpolynomialAt 0
  refine ⟨p, n, AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := 𝕜) (z₀ := 0)
    (fun x _ => hf.analyticAt x) (fun x _ => (partialSum p n).analyticAt x) ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : E) h.r_pos] with x hx
  simpa using h.eq_partialSum x hx n le_rfl

lemma induction_on [FiniteDimensional 𝕜 E] {P : (E → F) → Prop} (hf : IsPoly 𝕜 f)
    (c : ∀ a, P (fun _ => a))
    (add : ∀ g h, P g → P h → P (fun x => g x + h x))
    (smul : ∀ (L : E →ₗ[𝕜] 𝕜) g, P g → P (fun x => L x • g x)) : P f := by
  classical
  obtain ⟨p, n, rfl⟩ := hf.eq_partialSum
  have sum {ι : Type} {f : ι → E → F} (h : ∀ i, P (f i)) (s : Finset ι) :
      P (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact c _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add _ _ (h i) ih
  unfold FormalMultilinearSeries.partialSum
  refine sum (fun i => ?_) _
  let b := Module.finBasis 𝕜 E
  have eq (x : E) : p i (fun _ => x) =
      ∑ j : Fin i → Fin (Module.finrank 𝕜 E),
        (∏ k, b.coord (j k) x) • p i (fun k => b (j k)) := by
    conv => lhs; rw [← b.sum_repr x]
    rw [(p i).map_sum]
    congr 1
    ext j
    exact (p i).map_smul_univ _ _
  simp_rw [eq]
  refine sum (fun j => ?_) _
  induction (Finset.univ : Finset (Fin i)) using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_smul]; exact c _
  | @insert k s hk ih =>
    simp only [Finset.prod_insert hk, mul_smul]
    exact smul _ _ ih

lemma restrictScalars (K : Type*) [NontriviallyNormedField K] [NormedAlgebra K 𝕜]
    [NormedSpace K E] [NormedSpace K F] [IsScalarTower K 𝕜 E] [IsScalarTower K 𝕜 F]
    (hf : IsPoly 𝕜 f) : IsPoly K f := by
  obtain ⟨p, n, rfl⟩ := hf.eq_partialSum
  exact partialSum (fun i => (p i).restrictScalars K) n

/-- Homogenize a polynomial map after choosing some total degree. -/
lemma homogenize (hf : IsPoly 𝕜 f) :
    ∃ (d : ℕ) (g : 𝕜 × E → F), IsPoly 𝕜 g ∧
      ∀ (t : 𝕜) x, g (t, t • x) = (t ^ d) • f x := by
  obtain ⟨p, n, rfl⟩ := hf.eq_partialSum
  refine ⟨n, fun x => ∑ i ∈ Finset.range n,
    x.1 ^ (n-i) • p i (fun _ => x.2), by fun_prop, ?_⟩
  intro t x
  unfold FormalMultilinearSeries.partialSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(p i).map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← mul_smul, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]

open MvPolynomial

lemma mvPolynomial {ι A : Type*} [Fintype ι] [NormedCommRing A] [NormedAlgebra 𝕜 A]
    (p : MvPolynomial ι A) : IsPoly 𝕜 (fun x => p.eval x) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (eval i)

lemma mvPolynomial_iff {ι : Type*} [Fintype ι] [PreconnectedSpace 𝕜]
    {f : (ι → 𝕜) → 𝕜} :
    IsPoly 𝕜 f ↔ ∃ p : MvPolynomial ι 𝕜, ∀ x, p.eval x = f x := by
  refine ⟨?_, fun ⟨p,h⟩ => (mvPolynomial p).congr h⟩
  intro hf
  refine induction_on (P := fun f : (ι → 𝕜) → 𝕜 =>
    ∃ p : MvPolynomial ι 𝕜, ∀ x, p.eval x = f x) hf (fun a => ⟨C a, fun _ => eval_C _⟩) ?_ ?_
  · intro g h ig ih
    rcases ig with ⟨p,hp⟩
    rcases ih with ⟨q,hq⟩
    exact ⟨p+q, fun x => by rw [map_add, hp, hq]⟩
  · intro L g ig
    rcases ig with ⟨p,hp⟩
    refine ⟨(∑ i, X i * C (L (Pi.basisFun 𝕜 ι i))) * p, fun x => ?_⟩
    dsimp only
    rw [map_mul, hp, map_sum, smul_eq_mul]
    congr 1
    conv_rhs => rw [← (Pi.basisFun 𝕜 ι).sum_repr x]
    simp

end IsPoly

end OAI.NumberTheory.Transcendence
