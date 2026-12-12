module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vector-valued regular functions

`VRegular` means regular after composing with any linear functional.
This is the criterion for regularity in any (linear) affine coordinates on a
finite-dimensional vector space, and does not require specifying such coordinates.
It is useful e.g. for representations.

For a tangent vector D, we provide the vector-valued version `D.deriv f`
of the derivative `D.eval`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Module

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]

def VRegular (f : X → V) : Prop :=
  ∀ l : Dual ℂ V, Regular fun x => l (f x)

variable {f : X → V} {g : X → W}

theorem vRegular_const {v : V} : VRegular (fun _ : X => v) :=
  fun _ => regular_const

theorem vRegular_complex {f : X → ℂ} : VRegular f ↔ Regular f := by
  refine ⟨fun h => h LinearMap.id, fun h l => ?_⟩
  exact (h.smul (regular_const (y := l 1))).congr fun _ => by rw [← map_smul, smul_eq_mul, mul_one]

namespace VRegular

theorem comp (hf : VRegular f) {p : Y → X} (hp : Regular p) :
    VRegular fun y => f (p y) :=
  fun l => (hf l).comp hp

theorem map (hf : VRegular f) (L : V →ₗ[ℂ] W) :
    VRegular fun x => L (f x) := fun l => hf (l.comp L)

theorem congr (hf : VRegular f) {f' : X → V} (h : ∀ x, f x = f' x) : VRegular f' :=
  funext h ▸ hf

theorem of_map (L : V →ₗ[ℂ] W) (hL : Function.Injective L)
    (h : VRegular fun x => L (f x)) : VRegular f := by
  obtain ⟨p, hp⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  exact (map h p).congr fun _ => DFunLike.congr_fun hp _

theorem add {g : X → V} (hf : VRegular f) (hg : VRegular g) :
    VRegular fun x => f x + g x :=
  fun l => by simpa only [map_add] using (hf l).add (hg l)

theorem neg (hf : VRegular f) : VRegular fun x => -f x :=
  fun l => by simpa only [map_neg] using (hf l).neg

theorem sub {g : X → V} (hf : VRegular f) (hg : VRegular g) :
    VRegular fun x => f x - g x :=
  fun l => by simpa only [map_sub] using (hf l).sub (hg l)

theorem smul (hf : VRegular f) {c : X → ℂ} (hc : Regular c) :
    VRegular fun x => c x • f x :=
  fun l => by simpa only [map_smul] using hc.smul (hf l)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → V}
    (hf : ∀ i ∈ s, VRegular (f i)) :
    VRegular fun x => ∑ i ∈ s, f i x := fun l => by
  simp only [map_sum]
  exact regular_finsetSum s fun i hi => hf i hi l

theorem apply [FiniteDimensional ℂ V] {L : X → V →ₗ[ℂ] W}
    (hL : ∀ v, VRegular fun x => L x v)
    (hf : VRegular f) : VRegular fun x => L x (f x) := by
  let b := finBasis ℂ V
  have h : VRegular fun x => ∑ i, b.repr (f x) i • L x (b i) :=
    sum fun i _ => (hL _).smul (hf (b.coord i))
  apply h.congr
  intro x
  simp only [← map_smul, ← map_sum, b.sum_repr]

theorem bilinear [FiniteDimensional ℂ V] (hf : VRegular f) (hg : VRegular g)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] U) :
    VRegular fun x => B (f x) (g x) :=
  apply (L := fun x => B.flip (g x)) (fun v => hg.map (B v)) hf

theorem prod (hf : VRegular f) (hg : VRegular g) :
    VRegular fun x => (f x, g x) :=
  ((hf.map (LinearMap.inl ℂ V W)).add (hg.map (LinearMap.inr ℂ V W))).congr fun _ => by simp

end VRegular

theorem vRegular_pi {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)] {f : X → ∀ i, A i} :
    VRegular f ↔ ∀ i, VRegular fun x => f x i := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  have hv : VRegular fun x => ∑ i, Pi.single i (f x i) :=
    VRegular.sum fun i _ => (h i).map (LinearMap.single ℂ A i)
  exact hv.congr fun _ => LinearMap.sum_single_apply _ _

theorem vRegular_pi_complex {ι : Type} [Finite ι] {f : X → ι → ℂ} :
    VRegular f ↔ Regular f := by
  simp only [vRegular_pi, vRegular_complex, regular_pi_iff]

theorem vRegular_matrix {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n ℂ} :
    VRegular f ↔ Regular f := by
  change VRegular (fun x i j => f x i j) ↔ _
  simp only [vRegular_pi, vRegular_complex, regular_matrix_iff]

theorem vRegular_linearMap [FiniteDimensional ℂ V] {L : X → V →ₗ[ℂ] W} :
    VRegular L ↔ ∀ v, VRegular fun x => L x v := by
  refine ⟨fun h v => h.map (LinearMap.applyₗ v), fun h => ?_⟩
  let b := finBasis ℂ V
  apply VRegular.of_map (LinearMap.pi fun i => LinearMap.applyₗ (b i))
  · exact fun _ _ he => b.ext (fun i => congrFun he i)
  · exact vRegular_pi.mpr fun i => h _

theorem VRegular.mul {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {f g : X → A} (hf : VRegular f) (hg : VRegular g) :
    VRegular fun x => f x * g x :=
  hf.bilinear hg (LinearMap.mul ℂ A)

theorem vRegular_submodule {P : Submodule ℂ V} {f : X → P} :
    VRegular f ↔ VRegular fun x => (f x : V) :=
  ⟨fun h => h.map P.subtype, VRegular.of_map P.subtype P.subtype_injective⟩

theorem Regular.vMatrix {m n : Type} [Finite m] [Finite n] {f : X → Matrix m n ℂ}
    (hf : Regular f) : VRegular f := vRegular_matrix.mpr hf

theorem Regular.vPi {ι : Type} [Finite ι] {f : X → ι → ℂ}
    (hf : Regular f) : VRegular f := vRegular_pi_complex.mpr hf

theorem Regular.vComplex {f : X → ℂ} (hf : Regular f) : VRegular f :=
  vRegular_complex.mpr hf

theorem ext_by_dual {a b : V} (h : ∀ l : Dual ℂ V, l a = l b) : a = b :=
  sub_eq_zero.mp <| (forall_dual_apply_eq_zero_iff ℂ _).mp fun l => by rw [map_sub, h, sub_self]

namespace ZTangent

variable {x : X}
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]

theorem exists_deriv (D : ZTangent x) (hf : VRegular f) :
    ∃ v : V, ∀ l : Dual ℂ V, l v = D.eval fun z => l (f z) := by
  let T : Dual ℂ (Dual ℂ V) := {
    toFun l := D.eval fun z => l (f z)
    map_add' l l' := D.eval_add (hf l) (hf l')
    map_smul' c l := D.eval_const_mul _ _
  }
  obtain ⟨v, hv⟩ := (evalEquiv ℂ V).surjective T
  exact ⟨v, DFunLike.congr_fun hv⟩

open Classical in
/-- Derivative of a regular vector-valued function. -/
def deriv (D : ZTangent x) (f : X → V) : V :=
  if hf : VRegular f then (D.exists_deriv hf).choose else 0

theorem dual_deriv (D : ZTangent x) (hf : VRegular f) (l : Dual ℂ V) :
    l (D.deriv f) = D.eval (fun z => l (f z)) := by
  rw [deriv, dite_eq_left hf]
  exact (exists_deriv D hf).choose_spec l

theorem deriv_of_not (D : ZTangent x) (hf : ¬ VRegular f) : D.deriv f = 0 :=
  dite_eq_right hf

@[simp]
theorem add_deriv (D E : ZTangent x) (f : X → V) :
    (D + E).deriv f = D.deriv f + E.deriv f := by
  by_cases hf : VRegular f
  · exact ext_by_dual fun l => by rw [dual_deriv _ hf, map_add, dual_deriv _ hf,
      dual_deriv _ hf, add_eval]
  · simp [deriv_of_not _ hf]

@[simp]
theorem smul_deriv (c : ℂ) (D : ZTangent x) (f : X → V) :
    (c • D).deriv f = c • D.deriv f := by
  by_cases hf : VRegular f
  · exact ext_by_dual fun l => by rw [dual_deriv _ hf, map_smul, dual_deriv _ hf,
      smul_eval, smul_eq_mul]
  · simp [deriv_of_not _ hf]

def derivMap (x : X) (f : X → V) : ZTangent x →ₗ[ℂ] V where
  toFun D := D.deriv f
  map_add' D E := add_deriv D E _
  map_smul' c D := smul_deriv c D _

theorem derivMap_apply (D : ZTangent x) (f : X → V) : derivMap x f D = D.deriv f := rfl

@[simp]
theorem zero_deriv (f : X → V) : (0 : ZTangent x).deriv f = 0 := map_zero (derivMap x f)

variable (D : ZTangent x)

theorem deriv_congr {g : X → V} (h : ∀ y, f y = g y) : D.deriv f = D.deriv g :=
  congrArg D.deriv (funext h)

@[simp]
theorem deriv_const (v : V) : D.deriv (fun _ => v) = 0 :=
  ext_by_dual fun l => by rw [dual_deriv _ vRegular_const, map_zero, eval_const]

theorem deriv_map (hf : VRegular f) (L : V →ₗ[ℂ] W) :
    D.deriv (fun y => L (f y)) = L (D.deriv f) :=
  ext_by_dual fun l => (dual_deriv _ (hf.map L) l).trans (dual_deriv _ hf (l.comp L)).symm

theorem deriv_add {g : X → V} (hf : VRegular f) (hg : VRegular g) :
    D.deriv (fun y => f y + g y) = D.deriv f + D.deriv g := by
  apply ext_by_dual; intro l
  simp only [dual_deriv _ (hf.add hg), map_add, dual_deriv _ hf, dual_deriv _ hg]
  exact eval_add _ (hf l) (hg l)

theorem deriv_sub {g : X → V} (hf : VRegular f) (hg : VRegular g) :
    D.deriv (fun y => f y - g y) = D.deriv f - D.deriv g := by
  apply ext_by_dual; intro l
  simp only [dual_deriv _ (hf.sub hg), map_sub, dual_deriv _ hf, dual_deriv _ hg]
  exact eval_sub _ (hf l) (hg l)

theorem deriv_mem (P : Submodule ℂ V) (h : ∀ y, f y ∈ P) : D.deriv f ∈ P := by
  by_cases hf : VRegular f
  · rw [← Submodule.Quotient.mk_eq_zero]
    change P.mkQ _ = _
    rw [← D.deriv_map hf, D.deriv_congr (g := fun _ => 0), deriv_const]
    exact fun y => (Submodule.Quotient.mk_eq_zero P).mpr (h y)
  · rw [D.deriv_of_not hf]
    exact P.zero_mem

theorem dmapTo_deriv {p : X → Y} (hp : Regular p) {y : Y} (h : p x = y)
    {f : Y → V} (hf : VRegular f) :
    (hp.dmapTo h D).deriv f = D.deriv (fun z => f (p z)) :=
  ext_by_dual fun l => by
    rw [dual_deriv _ hf, dual_deriv _ (hf.comp hp), Regular.dmapTo_eval _ _ _ (hf l)]

theorem deriv_prod {y : Y} (E : ZTangent y) {f : X × Y → V} (hf : VRegular f) :
    (D.prod E).deriv f =
      D.deriv (fun z => f (z, y)) + E.deriv (fun z => f (x, z)) := by
  rw [prod, add_deriv, dmapTo_deriv _ _ _ hf, dmapTo_deriv _ _ _ hf]

@[simp]
theorem deriv_complex (f : X → ℂ) : D.deriv f = D.eval f := by
  by_cases hf : VRegular f
  · exact D.dual_deriv hf LinearMap.id
  · rw [D.deriv_of_not hf, eval_of_notMem]
    rwa [← regular_iff, ← vRegular_complex]

theorem deriv_bilinear (hf : VRegular f) (hg : VRegular g) (B : V →ₗ[ℂ] W →ₗ[ℂ] U) :
    D.deriv (fun z => B (f z) (g z)) = B (D.deriv f) (g x) + B (f x) (D.deriv g) := by
  let δ := (regular_id'.prodMk regular_id').dmap x D
  have he : δ = D.prod D :=
    regular_id'.dmapTo_pair regular_id' rfl rfl D
  have hb := (hf.comp regular_fst).bilinear (hg.comp regular_snd) B
  calc
    _ = δ.deriv (fun p => B (f p.1) (g p.2)) := (dmapTo_deriv _ _ _ hb).symm
    _ = _ := by
      rw [he, deriv_prod _ _ hb]
      exact congrArg₂ _ (D.deriv_map hf (B.flip (g x))) (D.deriv_map hg (B (f x)))

theorem deriv_smul {c : X → ℂ} (hc : Regular c) (hf : VRegular f) :
    D.deriv (fun z => c z • f z) = D.eval c • f x + c x • D.deriv f := by
  rw [← deriv_complex]
  exact deriv_bilinear _ hc.vComplex hf (LinearMap.lsmul ℂ V)

theorem deriv_sum {ι : Type*} {s : Finset ι} {f : ι → X → V}
    (hf : ∀ i ∈ s, VRegular (f i)) :
    D.deriv (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, D.deriv (f i) := by
  apply ext_by_dual; intro l
  rw [dual_deriv _ (VRegular.sum hf), map_sum]
  simp only [map_sum]
  rw [eval_sum _ (fun i hi => hf i hi l)]
  exact Finset.sum_congr rfl fun i hi => (dual_deriv _ (hf i hi) l).symm

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]

theorem deriv_mul {f g : X → A} (hf : VRegular f) (hg : VRegular g) :
    D.deriv (fun z => f z * g z) = D.deriv f * g x + f x * D.deriv g :=
  D.deriv_bilinear hf hg (LinearMap.mul ℂ A)

theorem deriv_const_mul {f : X → A} (hf : VRegular f) (a : A) :
    D.deriv (fun z => a * f z) = a * D.deriv f :=
  D.deriv_map hf (LinearMap.mul ℂ A a)

theorem deriv_mul_const {f : X → A} (hf : VRegular f) (a : A) :
    D.deriv (fun z => f z * a) = D.deriv f * a :=
  D.deriv_map hf ((LinearMap.mul ℂ A).flip a)

theorem deriv_units_inv {f : X → Aˣ}
    (hf : VRegular fun z => (f z).val)
    (hg : VRegular fun z => ((f z)⁻¹).val) :
    D.deriv (fun z => ((f z)⁻¹).val) =
      -(((f x)⁻¹).val * D.deriv (fun z => (f z).val) * ((f x)⁻¹).val) := by
  have h := D.deriv_mul hf hg
  simp only [Units.mul_inv, deriv_const] at h
  have h' := congrArg (((f x)⁻¹).val * ·) h
  rw [mul_zero, mul_add, ← mul_assoc, Units.inv_mul_cancel_left] at h'
  exact eq_neg_of_add_eq_zero_right h'.symm

end Algebra

/-! ## Affine coordinates -/

variable {m n : Type} [Finite m] [Finite n]

theorem deriv_pi_apply {f : X → n → ℂ} (hf : Regular f) (i : n) :
    D.deriv f i = D.eval (fun z => f z i) :=
  D.dual_deriv hf.vPi (LinearMap.proj i)

theorem deriv_matrix_apply {f : X → Matrix m n ℂ} (hf : Regular f) (i : m) (j : n) :
    D.deriv f i j = D.eval (fun z => f z i j) :=
  D.dual_deriv hf.vMatrix (Matrix.entryLinearMap ℂ ℂ i j)

theorem deriv_pi_injective (z : n → ℂ) :
    Function.Injective (derivMap z id) := by
  intro D E he
  apply ext_pi; intro i
  apply ext_complex
  rw [Regular.dmapTo_eval _ _ _ regular_id, Regular.dmapTo_eval _ _ _ regular_id]
  exact (D.deriv_pi_apply regular_id i).symm.trans
    ((congrFun he i).trans (E.deriv_pi_apply regular_id i))

omit [Finite m] [Finite n] in
theorem matrix_ext {z : Matrix m n ℂ} {D E : ZTangent z}
    (h : ∀ i j, D.eval (fun a => a i j) = E.eval (fun a => a i j)) :
    D = E := by
  change @Eq (ZTangent (fun i j => z i j)) D E
  apply ext_pi; intro i
  apply ext_pi; intro j
  apply ext_complex
  let row : Regular (fun a : m → n → ℂ => a i) := regular_apply i
  let entry : Regular (fun a : n → ℂ => a j) := regular_apply j
  have evaluate (v : ZTangent (fun i j => z i j)) :
      (entry.dmap (z i) (row.dmap z v)).eval id = v.eval (fun a => a i j) :=
    (entry.dmapTo_eval rfl _ regular_id).trans (row.dmapTo_eval rfl v entry)
  exact (evaluate D).trans ((h i j).trans (evaluate E).symm)

theorem deriv_matrix_injective (z : Matrix m n ℂ) :
    Function.Injective (derivMap z id) := by
  intro D E he
  exact matrix_ext fun i j =>
    (D.deriv_matrix_apply regular_id i j).symm.trans
      ((Matrix.ext_iff.mpr he i j).trans (E.deriv_matrix_apply regular_id i j))


private theorem deriv_units_injective {A : Type} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [Preaffine A] (hv : VRegular (id : A → A))
    (hi : ∀ a : A, Function.Injective (derivMap a id))
    (g : Aˣ) : Function.Injective (derivMap g Units.val) := by
  intro D E he
  apply zInducing_units.dmapTo_injective rfl
  apply ext_prod
  · apply hi
    simp only [Regular.dmapTo_dmapTo, derivMap_apply, dmapTo_deriv _ _ _ hv]
    exact he
  · apply hi
    simp only [Regular.dmapTo_dmapTo, derivMap_apply, dmapTo_deriv _ _ _ hv]
    have h1 : VRegular (fun g : Aˣ => g.val) := hv.comp regular_units_val
    have h2 : VRegular (fun g : Aˣ => (g⁻¹).val) := hv.comp regular_units_inv
    change D.deriv (fun g => (g⁻¹).val) = E.deriv (fun g => (g⁻¹).val)
    have he' : D.deriv (fun g => g.val) = E.deriv (fun g => g.val) := he
    rw [D.deriv_units_inv (f := fun g => g) h1 h2,
      E.deriv_units_inv (f := fun g => g) h1 h2, he']

theorem deriv_complex_injective (z : ℂ) : Function.Injective (derivMap z id) :=
  fun _ _ he => ext_complex (by simpa only [derivMap_apply, deriv_complex] using he)

theorem deriv_units_complex_injective (g : ℂˣ) : Function.Injective (derivMap g Units.val) :=
  deriv_units_injective regular_id.vComplex deriv_complex_injective g

open Matrix

theorem deriv_gl_injective {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : GL ι ℂ) : Function.Injective (derivMap g Units.val) :=
  deriv_units_injective regular_id.vMatrix deriv_matrix_injective g

end ZTangent
end OAI.NumberTheory.Transcendence.Groups
