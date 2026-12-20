module
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Tensor words on module families

Using the base-change predicate `IsBC` (the scalar extension along a ring map). For a
family of modules, `Expr.eval` evaluates a tensor expression using unit,
tensor product, dual. Along scalar extensions of finite projectives, `Expr.map` gives
the induced scalar extension of tensors (`Expr.map_bc`). In particular we can
change coefficients, compare theories and apply Frobenius (actually semilinear) on
tensor words, using one operation.

`Expr.fil` is tensor filtration at decreasing index.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Ogus

open TensorProduct Module

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}

section BC
variable {X X' : Type} [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
  {Y Y' : Type} [AddCommGroup Y] [Module S Y] [AddCommGroup Y'] [Module S Y']
  {f : X →ₛₗ[σ] Y} {g : X' →ₛₗ[σ] Y'}

lemma tensorBC (hf : IsBC σ f) (hg : IsBC σ g) : IsBC σ (TensorProduct.map f g) := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) _ at hf hg ⊢
  refine IsBC.of_equiv ((AlgebraTensorModule.distribBaseChange ..).trans
    (TensorProduct.congr hf.equiv hg.equiv)) ?_
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ a b => rw [tmul_add,map_add,a,b,map_add]

open Classical in
/-- Extend dual forms by the universal property of a scalar extension.
Fallback zero (not used when the vertical maps are BC). -/
def dualMap (f : X →ₛₗ[σ] Y) : Dual R X →ₛₗ[σ] Dual S Y :=
  if hf : IsBC σ f then
    { toFun := fun t => hf.lift (σ.toSemilinearMap.comp t)
      map_add' := by
        intro u v
        exact hf.ext (fun x => by simp)
      map_smul' := by
        intro a u
        exact hf.ext (fun x => by simp) }
  else 0

lemma dualMap_apply (hf : IsBC σ f) (u : Dual R X) (x : X) :
    dualMap f u (f x) = σ (u x) := by simp [dualMap,hf]

lemma dual_pair [Module.Finite R X] [Projective R X] :
    ∃ (n : ℕ) (a : Fin n → X) (b : Fin n → Dual R X), ∀ x, ∑ i, b i x • a i = x := by
  obtain ⟨n,p,s,h⟩ := Module.Finite.exists_comp_eq_id_of_projective R X
  let B := Pi.basisFun R (Fin n)
  refine ⟨n,fun i => p (B i),fun i => (B.coord i).comp s,fun x => ?_⟩
  change ∑ i, B.repr (s x) i • p (B i) = _
  simp only [← map_smul, ← map_sum,B.sum_repr]
  exact DFunLike.congr_fun h.2.2 x

lemma dual_pair_eq {n : ℕ} {a : Fin n → X} {b : Fin n → Dual R X}
    (h : ∀ x, ∑ i, b i x • a i = x) (t : Dual R X) :
    ∑ i, t (a i) • b i = t := by
  ext x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,smul_eq_mul]
  simp only [mul_comm (t _), ← smul_eq_mul, ← map_smul, ← map_sum, h]

lemma dualMapBC (hf : IsBC σ f) [Module.Finite R X] [Projective R X] :
    IsBC σ (dualMap f) := by
  obtain ⟨n,a,b,h⟩ := dual_pair (R := R) (X := X)
  have k (t : Dual S Y) : ∑ i, t (f (a i)) • dualMap f (b i) = t := by
    refine hf.ext fun x => ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,dualMap_apply hf,smul_eq_mul]
    simp only [mul_comm (t _), ← smul_eq_mul, ← map_smul, ← map_smulₛₗ, ← map_sum, h]
  refine IsBC.of_lift_unique _ fun P _ _ g => ?_
  let u : Dual S Y →ₗ[S] P := ∑ i, (Dual.eval S Y (f (a i))).smulRight (g (b i))
  refine ⟨u,fun x => ?_,fun v hv => LinearMap.ext fun t => ?_⟩
  · simp [u,dualMap_apply hf]
    simp only [← map_smulₛₗ, ← map_sum,dual_pair_eq h]
  · conv_lhs => rw [← k t]
    simp [u,hv]

end BC

def Bundle (R X : Type) [CommRing R] [AddCommGroup X] [Module R X] : Prop :=
  Module.Finite R X ∧ Projective R X

lemma Bundle.bc {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module S Y]
    {f : X → Y} (h : Bundle R X) (hf : IsBC σ f) : Bundle S Y := by
  obtain ⟨a,b⟩ := h
  let := σ.toAlgebra
  change IsBC (algebraMap R S) _ at hf
  exact ⟨.equiv hf.equiv,.of_equiv hf.equiv⟩

inductive Expr (J : Type)
  | atom (j : J)
  | unit
  | mul (x y : Expr J)
  | dual (x : Expr J)

namespace Expr
variable {J : Type}

/-- Tensor word on a module family. -/
@[implicit_reducible] def eval (X : J → ModuleCat.{0} R) : Expr J → ModuleCat.{0} R
  | atom j => X j
  | unit => ModuleCat.of R R
  | mul x y => ModuleCat.of R (eval X x ⊗[R] eval X y)
  | dual x => ModuleCat.of R (Dual R (eval X x))

variable {X : J → ModuleCat.{0} R} {Y : J → ModuleCat.{0} S} {Z : J → ModuleCat.{0} T}

def map (f : ∀ j, X j →ₛₗ[σ] Y j) : (e : Expr J) → e.eval X →ₛₗ[σ] e.eval Y
  | atom j => f j
  | unit => σ.toSemilinearMap
  | mul x y => TensorProduct.map (map f x) (map f y)
  | dual x => dualMap (map f x)

lemma eval_bundle (hx : ∀ j, Bundle R (X j)) (e : Expr J) : Bundle R (e.eval X) := by
  induction e with
  | atom j => exact hx j
  | unit => change Bundle R R; constructor <;> infer_instance
  | mul x y ih jh =>
    obtain ⟨_,_⟩ := ih
    obtain ⟨_,_⟩ := jh
    change Bundle R (x.eval X ⊗[R] y.eval X)
    constructor <;> infer_instance
  | dual x ih =>
    obtain ⟨_,_⟩ := ih
    change Bundle R (Dual R (x.eval X))
    constructor <;> infer_instance

variable {f : ∀ j, X j →ₛₗ[σ] Y j} {g : ∀ j, Y j →ₛₗ[τ] Z j}

/-- Induced maps on tensors are canonical scalar extension.
With the dual characterization `dualMap_apply`, this gives the literal tensor semantics
of `Expr.map`. -/
lemma map_bc (hx : ∀ j, Bundle R (X j)) (hf : ∀ j, IsBC σ (f j)) (e : Expr J) :
    IsBC σ (e.map f) := by
  induction e with
  | atom j => exact hf j
  | unit => exact IsBC.ringHom σ
  | mul x y ih jh => exact tensorBC ih jh
  | dual x ih =>
    obtain ⟨_,_⟩ := eval_bundle hx x
    exact dualMapBC ih

local instance (priority := 10) : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩

lemma map_comp (hx : ∀ j, Bundle R (X j)) (hf : ∀ j, IsBC σ (f j))
    (hg : ∀ j, IsBC τ (g j)) (e : Expr J) :
    e.map (fun j => (g j).comp (f j)) = (e.map g).comp (e.map f) := by
  induction e with
  | atom j => rfl
  | unit => rfl
  | mul x y ih jh =>
    simp only [map,ih,jh]
    exact TensorProduct.map_comp ..
  | dual x ih =>
    simp only [map,ih]
    have a := map_bc hx hf x
    have b := map_bc (fun j => (hx j).bc (hf j)) hg x
    have c : IsBC (τ.comp σ) ((x.map g).comp (x.map f)) := b.comp a
    refine LinearMap.ext fun u => c.ext fun v => ?_
    rw [dualMap_apply c,LinearMap.comp_apply,LinearMap.comp_apply,dualMap_apply b,dualMap_apply a]
    rfl

lemma map_comp_apply (hx : ∀ j, Bundle R (X j)) (hf : ∀ j, IsBC σ (f j))
    (hg : ∀ j, IsBC τ (g j))
    {ρ : R →+* T} {k : ∀ j, X j →ₛₗ[ρ] Z j}
    (h : τ.comp σ = ρ) (hk : ∀ j v, g j (f j v) = k j v)
    (e : Expr J) (v : e.eval X) :
    e.map g (e.map f v) = e.map k v := by
  subst ρ
  have : (fun j => (g j).comp (f j)) = k := funext fun j => LinearMap.ext (hk j)
  rw [← this, map_comp hx hf hg]; rfl

lemma map_id (e : Expr J) :
    e.map (fun j => LinearMap.id (R := R) (M := X j)) = LinearMap.id := by
  induction e with
  | atom => rfl
  | unit => rfl
  | mul x y ih jh =>
    simp only [map,ih,jh]
    exact TensorProduct.map_id
  | dual x ih =>
    simp only [map,ih]
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    have h := (IsBC.iff_bijective_id (LinearMap.id (R := R) (M := x.eval X))).mpr Function.bijective_id
    exact dualMap_apply h u v

/-- Compatibility round a square of BC maps, pointwise. -/
lemma map_square (hx : ∀ j, Bundle R (X j)) (hf : ∀ j, IsBC σ (f j))
    (hg : ∀ j, IsBC τ (g j))
    {S' : Type} [CommRing S'] {σ' : R →+* S'} {τ' : S' →+* T} {Y' : J → ModuleCat.{0} S'}
    {f' : ∀ j, X j →ₛₗ[σ'] Y' j} {g' : ∀ j, Y' j →ₛₗ[τ'] Z j}
    (hf' : ∀ j, IsBC σ' (f' j)) (hg' : ∀ j, IsBC τ' (g' j))
    (h : τ.comp σ = τ'.comp σ') (hk : ∀ j v, g j (f j v) = g' j (f' j v))
    (e : Expr J) (v : e.eval X) :
    e.map g (e.map f v) = e.map g' (e.map f' v) := by
  rw [← LinearMap.comp_apply (e.map g'), ← map_comp hx hf' hg']
  exact map_comp_apply hx hf hg h hk _ _

/-- Convolution of decreasing filtrations on the tensor, with dual filtration. -/
def fil (F : ∀ j, ℤ → Submodule R (X j)) :
    (e : Expr J) → ℤ → Submodule R (e.eval X)
  | atom j, p => F j p
  | unit, p => if p ≤ 0 then ⊤ else ⊥
  | mul x y, p =>
    ⨆ a, ⨆ b, ⨆ _ : a + b = p,
      Submodule.map₂ (TensorProduct.mk R _ _) (fil F x a) (fil F y b)
  | dual x, p => (fil F x (1-p)).dualAnnihilator

lemma fil_antitone (F : ∀ j, ℤ → Submodule R (X j)) (h : ∀ j, Antitone (F j)) (e : Expr J) :
    Antitone (e.fil F) := by
  induction e with
  | atom => exact h _
  | unit =>
    intro p q le
    simp only [fil]
    split_ifs <;> first | exact le_rfl | exact le_top | omega
  | mul x y _ ih =>
    intro p q le
    simp only [fil]
    refine iSup_le fun a => iSup_le fun b => iSup_le fun eq => ?_
    exact le_iSup_of_le a (le_iSup_of_le (p-a) (le_iSup_of_le (by omega)
      (Submodule.map₂_le_map₂ le_rfl (ih (by omega)))))
  | dual x ih =>
    intro p q le
    exact Submodule.dualAnnihilator_anti (ih (sub_le_sub_left le 1))

end Expr
end OAI.NumberTheory.Transcendence.PeriodRelations.Ogus
