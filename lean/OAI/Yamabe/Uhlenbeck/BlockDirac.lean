module

public import OAI.Yamabe.Uhlenbeck.Bootstrap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.Yamabe.Uhlenbeck.AlternatingForms
import OAI.Yamabe.Uhlenbeck.GaugeCalculus
import OAI.Yamabe.Uhlenbeck.GaugeCommutators
import OAI.Yamabe.Uhlenbeck.LpUniform
import OAI.Yamabe.Uhlenbeck.HardyCaccioppoli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# The block Dirac system

On a ball or punctured ball with a smooth moving frame, take an arbitrary
gauge group, connection, and field q. Assuming the equations for self-dual
curvature and div-grad q with appropriate weights on their RHS, we obtain a
closed Dirac system for the weight-one data (a curvature column and the
derivatives of q). Given bounded q, small curvature and frame, this yields
the full hypotheses of the bootstrapping procedure.

First we supply some algebra and notation for tuples; then the argument.

-/

namespace OAI

public section
noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

open scoped Yamabe.NormedInstances

namespace Yamabe.Uhlenbeck.Estimates.DiracClosure

/-!
## Clifford operator on four-tuples
-/

inductive Cycle : Fin 4 → Fin 4 → Fin 4 → Prop where
  | one   : Cycle 1 2 3
  | two   : Cycle 2 3 1
  | three : Cycle 3 1 2

theorem Cycle.rot {j k m} (h : Cycle j k m) : Cycle k m j := by
  cases h <;> constructor

theorem eq_zero_or_cycle (j : Fin 4) : j = 0 ∨ ∃ k m, Cycle j k m := by
  fin_cases j
  · exact .inl rfl
  · exact .inr ⟨_, _, Cycle.one⟩
  · exact .inr ⟨_, _, Cycle.two⟩
  · exact .inr ⟨_, _, Cycle.three⟩

theorem on_pairs (p : Fin 4 → Fin 4 → Prop)
    (diag : ∀ j, p j j) (zero : ∀ j, p 0 j)
    (pos : ∀ {j k m}, Cycle j k m → p k m)
    (symm : ∀ {j k}, p j k → p k j)
    (j k : Fin 4) : p j k := by
  fin_cases j
  · exact zero k
  · fin_cases k
    · exact symm (zero _)
    · exact diag _
    · exact pos .three
    · exact symm (pos .two)
  · fin_cases k
    · exact symm (zero _)
    · exact symm (pos .three)
    · exact diag _
    · exact pos .one
  · fin_cases k
    · exact symm (zero _)
    · exact pos .two
    · exact symm (pos .one)
    · exact diag _

abbrev FourComponents (E : Type) := PiLp 2 (fun _ : Fin 4 => E)

namespace FourComponents

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def cRaw (j : Fin 4) (u : FourComponents E) : FourComponents E :=
  ![u,
    !₂[u 1, -u 0, -u 3, u 2],
    !₂[u 2, u 3, -u 0, -u 1],
    !₂[u 3, -u 2, u 1, -u 0]] j

variable [FiniteDimensional ℝ E]

/-- Principal symbol of (div,curl+). -/
def symbol (j : Fin 4) : FourComponents E →L[ℝ] FourComponents E :=
  LinearMap.toContinuousLinearMap
    { toFun := cRaw j
      map_add' := by
        intro x y
        ext i
        fin_cases j <;> fin_cases i <;> simp [cRaw] <;> exact add_comm ..
      map_smul' := by
        intro a x
        ext i
        fin_cases j <;> fin_cases i <;> simp [cRaw] }

private theorem symbol_apply (j : Fin 4) (u : FourComponents E) : symbol j u = cRaw j u := rfl

theorem symbol_intertwines (f : E →L[ℝ] E) (j : Fin 4) (u v : FourComponents E)
    (h : ∀ i, v i = f (u i)) (i : Fin 4) :
    symbol j v i = f (symbol j u i) := by
  fin_cases j <;> fin_cases i <;> simp [symbol_apply, cRaw, h]

theorem symbol_inner (u : FourComponents E) (j k : Fin 4) :
    ⟪symbol j u, symbol k u⟫ = if j = k then ⟪u, u⟫ else 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;>
    simp [symbol_apply, cRaw, real_inner_comm, inner_neg_left, inner_neg_right] <;> abel

theorem symbol_clifford (a : Fin 4 → ℝ) (u : FourComponents E) :
    ‖∑ j, a j • symbol j u‖ ^ 2 = (∑ j, a j ^ 2) * ‖u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  simp only [inner_sum]
  simp only [real_inner_smul_left, real_inner_smul_right, symbol_inner]
  simp [mul_ite, Finset.sum_mul, pow_two, mul_assoc]

theorem symbol_sum_zero (d : Fin 4 → FourComponents E) :
    (∑ h, symbol h (d h)) 0 = ∑ h, d h h := by
  simp [Fin.sum_univ_four, symbol_apply, cRaw]

theorem symbol_sum_pos (d : Fin 4 → FourComponents E) {j k m} (c : Cycle j k m) :
    (∑ h, symbol h (d h)) j = d 0 j - d j 0 + (d k m - d m k) := by
  cases c <;> simp [Fin.sum_univ_four, symbol_apply, cRaw] <;> abel

end FourComponents

/-- Algebra used in differencing the matter Dirac equation. -/
theorem cliff_diag {ι E F : Type} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ι → E →L[ℝ] F) (c' : ι → F →L[ℝ] E)
    (diag : ∀ i x, c' i (c i x) = x)
    (off : ∀ i j, i ≠ j → ∀ x, c' i (c j x) = -c' j (c i x))
    (u : ι → ι → E) :
    ∑ i, u i i =
      (∑ i, c' i (∑ j, c j (u i j))) -
        (1/2 : ℝ) • ∑ i, ∑ j, c' i (c j (u i j - u j i)) := by
  classical
  have h : (2 : ℝ) • ∑ i, u i i =
      (∑ i, ∑ j, c' i (c j (u i j))) + ∑ i, ∑ j, c' i (c j (u j i)) := by
    rw [Finset.sum_comm (f := fun i j => c' i (c j (u j i)))]
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp only [diag, two_smul]
    · intro j _ hji
      rw [off j i hji, add_neg_cancel]
    · simp
  simp only [map_sum, map_sub, Finset.sum_sub_distrib]
  rw [← one_smul ℝ (∑ i, u i i), show (1:ℝ) = (1/2)*2 by norm_num, mul_smul, h]
  module

/-! ## Hilbert products in the block symbol -/

abbrev Pair (E F : Type) := WithLp 2 (E × F)

namespace Pair

abbrev mk {E F : Type} (u : E) (v : F) : Pair E F := WithLp.toLp 2 (u,v)

theorem ext {E F : Type} {x y : Pair E F}
    (h : x.fst = y.fst) (h' : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h h')

variable (E F : Type)
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] def cle : Pair E F ≃L[ℝ] E × F := WithLp.prodContinuousLinearEquiv ..

@[expose] def fstL : Pair E F →L[ℝ] E := WithLp.fstL ..

@[expose] def sndL : Pair E F →L[ℝ] F := WithLp.sndL ..

@[expose] def inl : E →L[ℝ] Pair E F :=
  (cle E F).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ..)

@[expose] def inr : F →L[ℝ] Pair E F :=
  (cle E F).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ..)

variable {E F}

theorem inl_eq (x : E) : inl E F x = mk x 0 := rfl

theorem inr_eq (y : F) : inr E F y = mk 0 y := rfl

theorem decomp (u : Pair E F) : inl E F u.fst + inr E F u.snd = u := by
  rw [inl_eq, inr_eq]
  apply ext <;> simp [mk]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem norm_le (u : Pair E F) : ‖u‖ ≤ ‖u.fst‖ + ‖u.snd‖ := by
  nlinarith [WithLp.prod_norm_sq_eq_of_L2 u, norm_nonneg u.fst, norm_nonneg u.snd]

end Pair

namespace FourComponents

abbrev mk {E : Type} (u : Fin 4 → E) : FourComponents E := WithLp.toLp 2 u

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def cle : FourComponents E ≃L[ℝ] (Fin 4 → E) :=
  PiLp.continuousLinearEquiv ..

@[expose] def proj (j : Fin 4) : FourComponents E →L[ℝ] E := PiLp.proj 2 _ j

@[expose] def single (j : Fin 4) : E →L[ℝ] FourComponents E :=
  (cle E).symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℝ (fun _ => E) j)

variable {E}

theorem proj_apply (u : FourComponents E) (j : Fin 4) : proj E j u = u j := rfl

theorem single_apply (j : Fin 4) (x : E) (k : Fin 4) :
    single E j x k = if k = j then x else 0 := by
  change (Pi.single j x : Fin 4 → E) k = _
  exact Pi.single_apply ..

theorem decomp (u : FourComponents E) : ∑ j, single E j (u j) = u := by
  ext k
  rw [← proj_apply, map_sum]
  simp [proj_apply, single_apply]

omit [NormedSpace ℝ E] in
theorem norm_proj_le (u : FourComponents E) (j : Fin 4) : ‖u j‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le ..

omit [NormedSpace ℝ E] in
theorem norm_sq (u : FourComponents E) : ‖u‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 ..

omit [NormedSpace ℝ E] in
theorem norm_pair_le {F : Type} [NormedAddCommGroup F] (x : FourComponents E) (y : FourComponents F) :
    ‖mk (fun j => Pair.mk (x j) (y j))‖ ≤ ‖x‖ + ‖y‖ := by
  let w := mk (fun j => Pair.mk (x j) (y j))
  have h : ‖w‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_sq, norm_sq, norm_sq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => WithLp.prod_norm_sq_eq_of_L2 (w j)
  change ‖w‖ ≤ _
  nlinarith [norm_nonneg x, norm_nonneg y]

end FourComponents

/-- Extra inner-product data compatible with a *given* real normed space structure.
Used on Lie algebras so that the Mathlib IPS instance extends the Lie-algebra
module structure definitionally even with the gauge group left generic. -/
class HasInnerProduct (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ip : E → E → ℝ
  norm_sq_eq (x : E) : ‖x‖ ^ 2 = ip x x
  symm (x y : E) : ip y x = ip x y
  add (x y z : E) : ip (x+y) z = ip x z + ip y z
  smul (x y : E) (r : ℝ) : ip (r • x) y = r * ip x y

namespace HasInnerProduct

variable (E : Type) [NormedAddCommGroup E]

@[expose, implicit_reducible] def ofIPS [InnerProductSpace ℝ E] : HasInnerProduct E where
  ip := inner ℝ
  norm_sq_eq x := (real_inner_self_eq_norm_sq x).symm
  symm := fun _ _ => real_inner_comm ..
  add := inner_add_left
  smul := fun _ _ _ => real_inner_smul_left ..

@[expose, implicit_reducible] def ips [NormedSpace ℝ E] [HasInnerProduct E] : InnerProductSpace ℝ E where
  inner := ip
  norm_sq_eq_re_inner := norm_sq_eq
  conj_inner_symm := symm
  add_left := add
  smul_left := smul

end HasInnerProduct

open Manifolds RadialGauge Filter Set

/-!
## DiracFamily for the covariant closure

Abstract gauge group G with Euclidean Lie algebra. The basic unknown `q` is in
a representation on Q. The frame varies smoothly including at the limit.
The weight-one block unknown `w` records frame derivatives of q and the
temporal-spatial curvature components.

To close a Dirac system on `w`, we will only need weight hypotheses on
the self-dual curvature (`SelfDualOrderZero`) and div-grad q (`LaplacianPolynomialGrowth`).
-/

@[expose] section

open scoped ContDiff

/-! ### Products of representations and sections -/

section Products

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

abbrev Rho (G T : Type) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] :=
  G →G (T ≃L[ℝ] T)

def IsOrthogonal {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (τ : Rho G T) : Prop :=
  ∀ g u, ‖τ g u‖ = ‖u‖

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def Intertwines (τ : Rho G E) (σ : Rho G F) (L : E →L[ℝ] F) : Prop :=
  ∀ g u, L (τ g u) = σ g (L u)

variable (τ : Rho G E) (σ : Rho G F)

variable {ι Q W : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {b : BootstrapData ι G Q W} {n : ℕ}
  [FiniteDimensional ℝ (Lie G)]

namespace Pair

def rep : Rho G (Pair E F) :=
  SmoothGroupHom.conjGL (SmoothGroupHom.prodGL τ σ) (cle E F).symm

omit [FiniteDimensional ℝ (Lie G)] in
theorem action (g : G) (x : Pair E F) :
    rep τ σ g x = mk (τ g x.fst) (σ g x.snd) := rfl

omit [FiniteDimensional ℝ (Lie G)] in
theorem fst_inter : Intertwines (rep τ σ) τ (fstL E F) :=
  fun _ _ => rfl

omit [FiniteDimensional ℝ (Lie G)] in
theorem snd_inter : Intertwines (rep τ σ) σ (sndL E F) :=
  fun _ _ => rfl

omit [FiniteDimensional ℝ (Lie G)] in
theorem inl_inter : Intertwines τ (rep τ σ) (inl E F) := by
  intro g u
  simp [action, inl_eq, mk]

omit [FiniteDimensional ℝ (Lie G)] in
theorem inr_inter : Intertwines σ (rep τ σ) (inr E F) := by
  intro g u
  simp [action, inr_eq, mk]

variable {τ σ}

omit [FiniteDimensional ℝ (Lie G)] in
theorem orth (h : IsOrthogonal τ) (h' : IsOrthogonal σ) : IsOrthogonal (rep τ σ) := by
  intro g x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, action]
  exact congrArg₂ (· + ·)
    (congrArg (· ^ 2) (h g x.fst)) (congrArg (· ^ 2) (h' g x.snd))

omit [FiniteDimensional ℝ (Lie G)] in
theorem sec {P : Bundle E4 G} {s : Set E4} {f : E4 → Pair E F}
    (h : SmoothSection P τ (fun x => (f x).fst) s)
    (h' : SmoothSection P σ (fun x => (f x).snd) s) :
    SmoothSection P (rep τ σ) f s := by
  have key := (h.linear _ (inl E F) (inl_inter τ σ)).add
    (h'.linear _ (inr E F) (inr_inter τ σ))
  simpa only [decomp] using key

omit [FiniteDimensional ℝ (Lie G)] in
theorem poly {f : ι → E4 → Pair E F}
    (h : b.PolynomialOrder τ n (fun i x => (f i x).fst))
    (h' : b.PolynomialOrder σ n (fun i x => (f i x).snd)) :
    b.PolynomialOrder (rep τ σ) n f := by
  have key := (h.lin _ (inl E F) (inl_inter τ σ)).add
    (h'.lin _ (inr E F) (inr_inter τ σ))
  simpa only [decomp] using key

end Pair

namespace FourComponents

def rep : Rho G (FourComponents E) :=
  SmoothGroupHom.conjGL (SmoothGroupHom.piGL (fun _ : Fin 4 => τ)) (cle E).symm

omit [FiniteDimensional ℝ (Lie G)] in
theorem action_apply (g : G) (x : FourComponents E) (j : Fin 4) :
    rep τ g x j = τ g (x j) := rfl

omit [FiniteDimensional ℝ (Lie G)] in
theorem single_inter (j : Fin 4) :
    Intertwines τ (rep τ) (single E j) := by
  intro g x
  ext k
  simp only [action_apply, single_apply]
  split <;> simp

variable {τ}

omit [FiniteDimensional ℝ (Lie G)] in
theorem orth (h : IsOrthogonal τ) : IsOrthogonal (rep τ) := by
  intro g u
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq]
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (h g (u j))

omit [FiniteDimensional ℝ (Lie G)] in
theorem sec {P : Bundle E4 G} {s : Set E4} {f : E4 → FourComponents E}
    (h : ∀ j, SmoothSection P τ (fun x => f x j) s) :
    SmoothSection P (rep τ) f s := by
  have key := SmoothSection.sum' fun j =>
    (h j).linear _ (single E j) (single_inter τ j)
  simpa only [decomp] using key

omit [FiniteDimensional ℝ (Lie G)] in
theorem poly {f : ι → E4 → FourComponents E}
    (h : ∀ j, b.PolynomialOrder τ n (fun i x => f i x j)) :
    b.PolynomialOrder (rep τ) n f := by
  have key := BootstrapData.PolynomialOrder.sum_all fun j =>
    (h j).lin _ (single E j) (single_inter τ j)
  simpa only [decomp] using key

end FourComponents

end Products

/-- On an abstract gauge Lie algebra, supply the compatible inner product via
`HasInnerProduct`. Deliberately not a global instance. -/
abbrev lieIPS (G : Type) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [HasInnerProduct (Lie G)] :
    InnerProductSpace ℝ (Lie G) := HasInnerProduct.ips (Lie G)

/-! ## Data for reduction -/

structure DiracFamily (ι G Q : Type) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q] where
  l : Filter ι
  punctured : Bool
  r : ℝ
  e : Fin 4 → FilterLimit l × E4 → E4
  co : Fin 4 → Fin 4 → FilterLimit l × E4 → ℝ
  P : ι → Bundle E4 G
  A : ι → Connection E4 G
  ρ : Rho G Q
  q : ι → E4 → Q

namespace DiracFamily

attribute [local instance] lieIPS

variable {ι G Q : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

def blockRep (ρ : Rho G Q) : Rho G (FourComponents (Pair Q (Lie G))) :=
  FourComponents.rep (Pair.rep ρ (Lie.Ad G))

variable (s : DiracFamily ι G Q)

abbrev σ := blockRep s.ρ

abbrev dom := region s.punctured s.r

/-- Frame fields on each slice. -/
def X (j : Fin 4) (i : ι) (x : E4) : E4 :=
  s.e j (.at i, x)

/-- Gauge covariant derivative in a frame direction, acting on families. -/
def δ (τ : Rho G T) (j : Fin 4) (u : ι → E4 → T) (i : ι) (x : E4) : T :=
  covariantDeriv (s.P i) (s.A i) τ (s.X j i x) (u i) x

def ν (j : Fin 4) : ι → E4 → Q := s.δ s.ρ j s.q

/-- Curvature in the moving frame (`curvatureComponents` is in fixed coordinates). -/
def F (j k : Fin 4) (i : ι) (x : E4) : Lie G :=
  (s.P i).curvature (s.A i) x ![s.X j i x, s.X k i x]

/-- First column of curvature data we use: temporal-spatial components. -/
abbrev b (j : Fin 4) := s.F 0 j

def w (i : ι) (x : E4) : FourComponents (Pair Q (Lie G)) :=
  FourComponents.mk (fun j => Pair.mk (s.ν j i x) (s.b j i x))

/-- The background for the Boot theorem and its polynomial calculus. -/
@[implicit_reducible] def bg : BootstrapData ι G Q (FourComponents (Pair Q (Lie G))) where
  filter := s.l
  punctured := s.punctured
  radius := s.r
  bundle := s.P
  connection := s.A
  representation := s.ρ
  symbol := s.σ
  q := s.q
  w := s.w

structure Regular : Prop where
  fields : ∀ᶠ i in s.l, RegularConnection (s.P i) (s.A i) s.dom ∧ SmoothSection (s.P i) s.ρ (s.q i) s.dom
  frame : ∀ j, s.bg.SmoothCoefficient (s.e j)
  coframe : ∀ j k, s.bg.SmoothCoefficient (s.co j k)
  expansion : ∀ᶠ i in s.l, ∀ x ∈ s.dom, ∀ j,
    E4.basis j = ∑ k, s.co j k (.at i,x) • s.X k i x

/-- Algebraic hypothesis on the curvature: self-dual part has weight zero. -/
def SelfDualOrderZero : Prop := ∀ {j k m}, Cycle j k m →
  s.bg.PolynomialOrder (Lie.Ad G) 0 (fun i x => s.F 0 j i x + s.F k m i x)

/-- Formal div-grad (no frame connection correction). -/
def lap₀ (τ : Rho G T) (u : ι → E4 → T) (i : ι) (x : E4) : T :=
  ∑ j, s.δ τ j (s.δ τ j u) i x

/-- Algebraic hypothesis on second derivatives of q. -/
def LaplacianPolynomialGrowth : Prop :=
  s.bg.PolynomialOrder s.ρ 1 (s.lap₀ s.ρ s.q)

/-- DiracClosure of the four-component Dirac system on a variable. -/
structure DiracClosureRelation (τ : Rho G T) (u : Fin 4 → ι → E4 → T) : Prop where
  div : s.bg.PolynomialOrder τ 1 (fun i x => ∑ j, s.δ τ j (u j) i x)
  curl : ∀ {j k m}, Cycle j k m → s.bg.PolynomialOrder τ 1 (fun i x =>
    s.δ τ 0 (u j) i x - s.δ τ j (u 0) i x +
      (s.δ τ k (u m) i x - s.δ τ m (u k) i x))

/-! ### Consequences of regularity and the definition of the block variable -/

/-- Smoothness needed on a single slice. -/
structure SmoothAtSlice (i : ι) : Prop where
  regularConnection : RegularConnection (s.P i) (s.A i) s.dom
  q : SmoothSection (s.P i) s.ρ (s.q i) s.dom
  frame : ∀ j, ContDiffOn ℝ ∞ (s.X j i) s.dom

variable {s}

namespace SmoothAtSlice

variable {i : ι}

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
theorem δ_sec (h : s.SmoothAtSlice i) {τ : Rho G T} {u : ι → E4 → T}
    (hu : SmoothSection (s.P i) τ (u i) s.dom) (j : Fin 4) :
    SmoothSection (s.P i) τ (s.δ τ j u i) s.dom :=
  hu.covariantDeriv_field_sec h.regularConnection (h.frame j)

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
theorem ν_sec (h : s.SmoothAtSlice i) (j : Fin 4) :
    SmoothSection (s.P i) s.ρ (s.ν j i) s.dom :=
  h.δ_sec h.q j

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
theorem F_sec (h : s.SmoothAtSlice i) (j k : Fin 4) :
    SmoothSection (s.P i) (Lie.Ad G) (s.F j k i) s.dom :=
  h.regularConnection.curvature_field_sec (h.frame j) (h.frame k)

omit [HasInnerProduct (Lie G)] in
theorem w_sec (h : s.SmoothAtSlice i) :
    SmoothSection (s.P i) s.σ (s.w i) s.dom :=
  FourComponents.sec fun j => Pair.sec (h.ν_sec j) (h.F_sec 0 j)

end SmoothAtSlice

theorem poly_ν (s : DiracFamily ι G Q) (j : Fin 4) : s.bg.PolynomialOrder s.ρ 1 (s.ν j) :=
  s.bg.poly_w.lin s.ρ
    ((Pair.fstL Q (Lie G)).comp (FourComponents.proj _ j)) (fun _ _ => rfl)

theorem poly_b (s : DiracFamily ι G Q) (j : Fin 4) :
    s.bg.PolynomialOrder (Lie.Ad G) 1 (s.b j) :=
  s.bg.poly_w.lin (Lie.Ad G)
    ((Pair.sndL Q (Lie G)).comp (FourComponents.proj _ j)) (fun _ _ => rfl)

namespace Regular

theorem eventually_smoothAtSlice (h : s.Regular) : ∀ᶠ i in s.l, s.SmoothAtSlice i := by
  have he : ∀ j, ∀ᶠ i in s.l, ContDiffOn ℝ ∞ (s.X j i) s.dom :=
    fun j => (h.frame j).contDiffOn
  filter_upwards [h.fields, eventually_all.2 he] with i hi he
  exact ⟨hi.1, hi.2, he⟩

theorem valid (h : s.Regular) : s.bg.EventuallySmooth := by
  filter_upwards [h.eventually_smoothAtSlice] with i hi
  exact ⟨hi.regularConnection, hi.q, hi.w_sec⟩

/-- The weight-one assertion for the coordinate gradient follows from the
definition of the block variable (and the change of frame). -/
theorem grad (h : s.Regular) : s.bg.PolynomialGradient := by
  intro j
  refine (BootstrapData.PolynomialOrder.sum_all fun k => (h.coframe j k).field.smul0 (s.poly_ν k)).congr ?_
  filter_upwards [h.expansion] with i hi
  intro x hx
  change (∑ k, s.co j k (.at i,x) • s.ν k i x) =
    dv (s.P i) (s.A i) s.ρ j (s.q i) x
  simp only [ν, δ, dv, covariantDeriv, hi x hx j, map_sum, map_smul]

theorem delta (h : s.Regular) {τ : Rho G T} {n : ℕ} {u : ι → E4 → T}
    (hu : s.bg.PolynomialOrder τ n u) (j : Fin 4) :
    s.bg.PolynomialOrder τ (n+1) (s.δ τ j u) :=
  hu.covariantDeriv h.valid h.grad (h.frame j).field

end Regular

end DiracFamily

end

theorem alt_swap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : Alternating E4 V 2) (x y : E4) : ω ![x,y] = -ω ![y,x] := by
  have hv : ![x,y] = ![y,x] ∘ Equiv.swap 0 1 := by
    funext a
    fin_cases a <;> simp
  rw [hv]
  exact ω.toAlternatingMap.map_swap _ Fin.zero_ne_one

namespace DiracFamily

attribute [local instance] lieIPS

variable {ι G Q : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

/-!
## Curvature part of the closure

If the self-dual curvature has weight zero, all curvature components have weight
one by reconstruction. Then Bianchi gives closure of the Dirac equation on the
temporal-spatial components.
-/

section

variable {s : DiracFamily ι G Q}

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
theorem F_swap (s : DiracFamily ι G Q) (j k : Fin 4) (i : ι) (x : E4) :
    s.F k j i x = -s.F j k i x :=
  alt_swap ..

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
theorem F_self (s : DiracFamily ι G Q) (j : Fin 4) (i : ι) (x : E4) :
    s.F j j i x = 0 := by
  unfold F
  exact ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (by rfl) Fin.zero_ne_one

theorem SelfDualOrderZero.curvature_frame (hs : s.SelfDualOrderZero) (j k : Fin 4) :
    s.bg.PolynomialOrder (Lie.Ad G) 1 (s.F j k) := by
  refine on_pairs (fun j k => s.bg.PolynomialOrder (Lie.Ad G) 1 (s.F j k)) ?_ ?_ ?_ ?_ j k
  · intro j
    refine BootstrapData.PolynomialOrder.zero.congr (.of_forall ?_)
    intro i x _
    exact (s.F_self j i x).symm
  · exact s.poly_b
  · intro j k m c
    refine (((hs c).mono (Nat.zero_le 1)).sub (s.poly_b j)).congr (.of_forall ?_)
    intro i x _
    exact add_sub_cancel_left ..
  · intro j k p
    exact p.neg.congr (.of_forall fun i x _ => (s.F_swap j k i x).symm)

/-- Return from frame components to coordinate components. -/
theorem Regular.curvature_coord (h : s.Regular) (hs : s.SelfDualOrderZero) (j k : Fin 4) :
    s.bg.PolynomialOrder (Lie.Ad G) 1 (fun i => curvatureComponents (s.P i) (s.A i) j k) := by
  refine (BootstrapData.PolynomialOrder.sum_all fun a => BootstrapData.PolynomialOrder.sum_all fun b =>
    (h.coframe j a).field.smul0 ((h.coframe k b).field.smul0
      (hs.curvature_frame a b))).congr ?_
  filter_upwards [h.expansion] with i hi
  intro x hx
  exact (alt_expand _ (hi x hx j) (hi x hx k)).symm

/-! ### Bianchi identity -/

private def bracket (s : DiracFamily ι G Q) (j k : Fin 4) (i : ι) (x : E4) : E4 :=
  fderiv ℝ (s.X k i) x (s.X j i x) - fderiv ℝ (s.X j i) x (s.X k i x)

/-- Frame brackets have weight 0. -/
private theorem Regular.poly_bracket (h : s.Regular) (j k : Fin 4) :
    s.bg.PolynomialOrder (SmoothGroupHom.trivialGL G E4) 0 (s.bracket j k) := by
  have p (j k : Fin 4) := (h.frame k).fderiv_poly.bil (h.frame j).field
    (SmoothGroupHom.trivialGL G E4) (ContinuousLinearMap.id ℝ (E4 →L[ℝ] E4))
    (fun _ _ _ => rfl)
  exact (p j k).sub (p k j)

private abbrev dF (s : DiracFamily ι G Q) (j k m : Fin 4) :=
  s.δ (Lie.Ad G) j (s.F k m)

/-- Bianchi means a cyclic sum of curvature derivatives has weight 1 (rather than 2). -/
private theorem Regular.bianchi (h : s.Regular) (hs : s.SelfDualOrderZero) (j k m : Fin 4) :
    s.bg.PolynomialOrder (Lie.Ad G) 1 (fun i x =>
      s.dF j k m i x + s.dF k m j i x + s.dF m j k i x) := by
  have p (j k m : Fin 4) := BootstrapData.PolynomialOrder.curvature (h.curvature_coord hs)
    (h.poly_bracket j k) (h.frame m).field
  refine (((p j k m).add (p k m j)).add (p m j k)).congr ?_
  filter_upwards [h.eventually_smoothAtSlice] with i hi
  intro x hx
  exact (covariantDeriv_bianchi_field hi.regularConnection (hi.frame j) (hi.frame k) (hi.frame m) hx).symm

omit [HasInnerProduct (Lie G)] in
private theorem SmoothAtSlice.dF_skew {i : ι} (h : s.SmoothAtSlice i) {x} (hx : x ∈ s.dom)
    (j k m : Fin 4) :
    s.dF j m k i x = -s.dF j k m i x := by
  have hf : s.F m k i = fun y => -s.F k m i y := funext (s.F_swap k m i)
  unfold dF δ
  rw [hf]
  exact covariantDeriv_neg h.regularConnection (h.F_sec k m) hx _

omit [HasInnerProduct (Lie G)] in
private theorem SmoothAtSlice.dF_zero {i : ι} (h : s.SmoothAtSlice i) {x} (hx : x ∈ s.dom)
    (j : Fin 4) :
    s.dF j 0 0 i x = 0 := by
  have he : (2 : ℝ) • s.dF j 0 0 i x = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact h.dF_skew hx j 0 0
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

/-- The derivative of a self-dual component has weight 1. -/
private theorem Regular.dsd (h : s.Regular) (hs : s.SelfDualOrderZero)
    (t : Fin 4) {j k m} (c : Cycle j k m) :
    s.bg.PolynomialOrder (Lie.Ad G) 1 (fun i x => s.dF t 0 j i x + s.dF t k m i x) := by
  refine (h.delta (hs c) t).congr ?_
  filter_upwards [h.eventually_smoothAtSlice] with i hi
  intro x hx
  exact covariantDeriv_add hi.regularConnection (hi.F_sec 0 j) (hi.F_sec k m) hx _

theorem Regular.b_dc (h : s.Regular) (hs : s.SelfDualOrderZero) : s.DiracClosureRelation
    (Lie.Ad G) s.b where
  div := by
    change s.bg.PolynomialOrder (Lie.Ad G) 1 (fun i x => ∑ j, s.dF j 0 j i x)
    -- Use spatial Bianchi (123).
    refine ((((h.dsd hs 1 .one).add (h.dsd hs 2 .two)).add
      (h.dsd hs 3 .three)).sub (h.bianchi hs 1 2 3)).congr ?_
    filter_upwards [h.eventually_smoothAtSlice] with i hi
    intro x hx
    rw [Fin.sum_univ_four, hi.dF_zero hx 0]
    abel
  curl {j k m} c := by
    change s.bg.PolynomialOrder (Lie.Ad G) 1 (fun i x => s.dF 0 0 j i x - s.dF j 0 0 i x +
      (s.dF k 0 m i x - s.dF m 0 k i x))
    refine ((h.dsd hs 0 c).sub (h.bianchi hs 0 k m)).congr ?_
    filter_upwards [h.eventually_smoothAtSlice] with i hi
    intro x hx
    rw [hi.dF_zero hx j, hi.dF_skew hx k 0 m]
    abel

/-! ### Commuting second derivatives -/

theorem Regular.cross (h : s.Regular) (hs : s.SelfDualOrderZero)
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {τ : Rho G T} {u : ι → E4 → T} (hu : s.bg.PolynomialOrder τ 0 u)
    (j k : Fin 4) :
    s.bg.PolynomialOrder τ 1 (fun i x =>
      s.δ τ j (s.δ τ k u) i x - s.δ τ k (s.δ τ j u) i x) :=
  hu.covariantDeriv_comm h.valid h.grad (h.curvature_coord hs) (h.frame j) (h.frame k)

theorem Regular.ν_dc (h : s.Regular) (hs : s.SelfDualOrderZero) (ht : s.LaplacianPolynomialGrowth) :
    s.DiracClosureRelation s.ρ s.ν where
  div := ht
  curl {j k m} _ :=
    (h.cross hs s.bg.poly_q 0 j).add (h.cross hs s.bg.poly_q k m)

end

/-!
## Closing the Dirac system

The block variable satisfies a Clifford system of weight one, given our
hypotheses on the self-dual curvature and div-grad.

Also: how a matter Dirac equation controls the div-grad weight.
-/

section

variable {s : DiracFamily ι G Q}
  {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

private abbrev diracField (s : DiracFamily ι G Q) :=
  s.bg.dirac s.e FourComponents.symbol s.w

/-- If we have closure on a block projection, the corresponding component of
the block Dirac image has weight one. -/
private theorem Regular.dw_proj (h : s.Regular) {τ : Rho G T}
    (π : Pair Q (Lie G) →L[ℝ] T)
    (he : Intertwines (Pair.rep s.ρ (Lie.Ad G)) τ π)
    (hdc : s.DiracClosureRelation τ (fun j i x => π (s.w i x j)))
    (j : Fin 4) :
    s.bg.PolynomialOrder τ 1 (fun i x => π (s.diracField i x j)) := by
  have hp {i : ι} (hi : s.SmoothAtSlice i) {x} (hx : x ∈ s.dom) (a b : Fin 4) :
      π (s.δ s.σ a s.w i x b) = s.δ τ a (fun i x => π (s.w i x b)) i x :=
    (covariantDeriv_linear hi.regularConnection hi.w_sec _ (π.comp (FourComponents.proj _ b))
      (fun g u => he g (u b)) hx (s.X a i x)).symm
  have hd (i : ι) (x : E4) :
      s.diracField i x = ∑ j, FourComponents.symbol j (s.δ s.σ j s.w i x) := rfl
  rcases eq_zero_or_cycle j with rfl | ⟨k, m, c⟩
  · refine hdc.div.congr ?_
    filter_upwards [h.eventually_smoothAtSlice] with i hi
    intro x hx
    rw [hd, FourComponents.symbol_sum_zero, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hp hi hx j j).symm
  · refine (hdc.curl c).congr ?_
    filter_upwards [h.eventually_smoothAtSlice] with i hi
    intro x hx
    rw [hd, FourComponents.symbol_sum_pos _ c, map_add, map_sub, map_sub]
    rw [hp hi hx 0 j, hp hi hx j 0, hp hi hx k m, hp hi hx m k]

theorem Regular.dirac (h : s.Regular) (hs : s.SelfDualOrderZero) (ht : s.LaplacianPolynomialGrowth) :
    s.bg.PolynomialOrder s.σ 1 (s.bg.dirac s.e FourComponents.symbol s.w) := by
  refine FourComponents.poly fun j => Pair.poly ?_ ?_
  · exact h.dw_proj (Pair.fstL Q (Lie G)) (Pair.fst_inter _ _) (h.ν_dc hs ht) j
  · exact h.dw_proj (Pair.sndL Q (Lie G)) (Pair.snd_inter _ _) (h.b_dc hs) j

theorem symbol_equiv (ρ : Rho G Q) (j : Fin 4) (g : G) (u : FourComponents (Pair Q (Lie G))) :
    FourComponents.symbol j (blockRep ρ g u) = blockRep ρ g (FourComponents.symbol j u) := by
  ext1 k
  exact FourComponents.symbol_intertwines (Pair.rep ρ (Lie.Ad G) g).toContinuousLinearMap
    j u _ (fun _ => rfl) k

/-! ### Matter Dirac equation -/

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- Algebraic trick for a constituent of q (or any weight-zero term)
satisfying a Dirac equation. -/
theorem Regular.trace_cliff (h : s.Regular) (hs : s.SelfDualOrderZero)
    {τ : Rho G T} {υ : Rho G U}
    (c : Fin 4 → T →L[ℝ] U) (c' : Fin 4 → U →L[ℝ] T)
    (diag : ∀ i x, c' i (c i x) = x)
    (off : ∀ i j, i ≠ j → ∀ x, c' i (c j x) = -c' j (c i x))
    (he : ∀ i, Intertwines τ υ (c i))
    (he' : ∀ i, Intertwines υ τ (c' i))
    {u : ι → E4 → T} (hu : s.bg.PolynomialOrder τ 0 u)
    (hd : s.bg.PolynomialOrder υ 0 (fun i x => ∑ k, c k (s.δ τ k u i x))) :
    s.bg.PolynomialOrder τ 1 (s.lap₀ τ u) := by
  -- Differentiate the Dirac equation in each frame direction.
  have hrow (j : Fin 4) : s.bg.PolynomialOrder υ 1
      (fun i x => ∑ k, c k (s.δ τ j (s.δ τ k u) i x)) := by
    refine (h.delta hd j).congr ?_
    filter_upwards [h.eventually_smoothAtSlice, hu.sec h.valid] with i hi hsec
    intro x hx
    have hs' (k : Fin 4) := (hi.δ_sec hsec k).linear _ (c k) (he k)
    exact (covariantDeriv_sum' hi.regularConnection hs' hx (s.X j i x)).trans
      (Finset.sum_congr rfl fun k _ =>
        covariantDeriv_linear hi.regularConnection (hi.δ_sec hsec k) _ (c k) (he k) hx _)
  -- Weight calculus and the algebraic Clifford identity.
  have hhalf : s.bg.PolynomialOrder (SmoothGroupHom.trivialGL G ℝ) 0 (fun _ _ => (1:ℝ)/2) :=
    BootstrapData.PolynomialOrder.const _ (fun _ => rfl)
  have hfirst := BootstrapData.PolynomialOrder.sum_all fun j => (hrow j).lin τ (c' j) (he' j)
  have hsecond := BootstrapData.PolynomialOrder.sum_all fun j => BootstrapData.PolynomialOrder.sum_all fun k =>
    ((h.cross hs hu j k).lin υ (c k) (he k)).lin τ (c' j) (he' j)
  exact (hfirst.sub (hhalf.smul0 hsecond)).congr (.of_forall fun i x _ =>
    (cliff_diag c c' diag off (fun j k => s.δ τ j (s.δ τ k u) i x)).symm)

/-- Checking div-grad in a summand: it commutes with projection. -/
theorem Regular.trace_proj (h : s.Regular)
    {τ : Rho G T}
    (π : Q →L[ℝ] T)
    (he : Intertwines s.ρ τ π)
    (hp : s.bg.PolynomialOrder τ 1 (s.lap₀ τ (fun i x => π (s.q i x)))) :
    s.bg.PolynomialOrder τ 1 (fun i x => π (s.lap₀ s.ρ s.q i x)) := by
  refine hp.congr ?_
  filter_upwards [h.eventually_smoothAtSlice] with i hi
  intro x hx
  rw [lap₀, lap₀, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hδ : EqOn (s.δ τ j (fun i x => π (s.q i x)) i)
      (fun y => π (s.ν j i y)) s.dom :=
    fun y hy => covariantDeriv_linear hi.regularConnection hi.q _ π he hy (s.X j i y)
  exact (covariantDeriv_congr _ _ _ hi.regularConnection.op hδ hx _).trans
    (covariantDeriv_linear hi.regularConnection (hi.ν_sec j) _ π he hx _)

end

/-!
## Bootstrapping the closed system

First obtain the missing L² bound on the block variable via a scalar current.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- Curvature threshold for our block representation. -/
@[expose] def curvSmall (ρ : Rho G Q) : ℝ :=
  hardySmall / (1 + ‖(blockRep ρ).dLie‖)

omit [HasInnerProduct (Lie G)] in
theorem curvSmall_pos (ρ : Rho G Q) : 0 < curvSmall ρ :=
  div_pos hardySmall_pos (by positivity)

/-- The additional hypotheses for the estimates, including smallness. -/
structure Bounds (s : DiracFamily ι G Q) : Prop where
  qOrth : IsOrthogonal s.ρ
  adOrth : IsOrthogonal (Lie.Ad G)
  bdd : s.bg.FieldBounded
  close : ∀ᶠ i in s.l, ∀ j, ∀ x ∈ s.dom, ‖s.X j i x - E4.basis j‖ ≤ BootstrapData.frameThresh
  small : ∀ᶠ i in s.l, ∀ j k,
    LpBound (volume.restrict s.dom) 2 (curvatureComponents (s.P i) (s.A i) j k) (curvSmall s.ρ)

variable (s : DiracFamily ι G Q)

/-- Four frame derivatives as a single variable. -/
private def gradQ (i : ι) (x : E4) : FourComponents Q :=
  FourComponents.mk fun j => s.ν j i x

private def electric (i : ι) (x : E4) : FourComponents (Lie G) :=
  FourComponents.mk fun j => s.b j i x

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
private theorem w_le (i : ι) (x : E4) :
    ‖s.w i x‖ ≤ ‖s.gradQ i x‖ + ‖s.electric i x‖ :=
  FourComponents.norm_pair_le (s.gradQ i x) (s.electric i x)

/-! ### Bounds before treating q derivatives -/

variable {s}

private theorem interiorLpBound_frame (h : s.Regular) (hb : s.Bounds) (j : Fin 4) :
    InteriorLpBound s.l s.punctured s.r ∞ (s.X j) :=
  InteriorLpBound.of_interior_bound ((h.frame j).field.bound hb.bdd)

private theorem interiorLpBound_frame_der (h : s.Regular) (hb : s.Bounds) (j : Fin 4) :
    InteriorLpBound s.l s.punctured s.r ∞ (fun i => fderiv ℝ (s.X j i)) :=
  InteriorLpBound.of_interior_bound ((h.frame j).fderiv_poly.bound hb.bdd)

private theorem interiorLpBound_curvature_coord (hb : s.Bounds) (j k : Fin 4) :
    InteriorLpBound s.l s.punctured s.r 2 (fun i => curvatureComponents (s.P i) (s.A i) j k) := by
  have h : UniformLpBound s.l (volume.restrict s.dom) 2 (fun i => curvatureComponents (s.P i) (s.A i) j k) :=
    ⟨curvSmall s.ρ, hb.small.mono fun i hi => hi j k⟩
  exact fun r _ hr => h.subset (region_mono hr.le)

private theorem interiorLpBound_curvature_frame (h : s.Regular) (hb : s.Bounds) (j k : Fin 4) :
    InteriorLpBound s.l s.punctured s.r 2 (s.F j k) := by
  have p (a b : Fin 4) := (interiorLpBound_frame h hb a).linear (E4.proj b)
  refine (InteriorLpBound.sum_all fun a => InteriorLpBound.sum_all fun b =>
    (p j a).smul (r := 2) ((p k b).smul (r := 2) (interiorLpBound_curvature_coord hb a b))).congr ?_
  exact .of_forall fun i x _ =>
    (alt_expand _ (E4.sum_smul_basis (s.X j i x)).symm
      (E4.sum_smul_basis (s.X k i x)).symm).symm

private theorem interiorLpBound_electric (h : s.Regular) (hb : s.Bounds) :
    InteriorLpBound s.l s.punctured s.r 2 s.electric :=
  (InteriorLpBound.pi (fun j => interiorLpBound_curvature_frame h hb 0 j)).linear
    (FourComponents.cle (Lie G)).symm.toContinuousLinearMap

/-! ### Initial L² bound by Caccioppoli -/

private def current (s : DiracFamily ι G Q) (i : ι) (j : Fin 4) (x : E4) : ℝ :=
  ⟪s.ν j i x, s.q i x⟫

private def flux (s : DiracFamily ι G Q) (i : ι) (x : E4) : ℝ :=
  ∑ j, fderiv ℝ (s.current i j) x (s.X j i x)

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
/-- Pointwise divergence computation. -/
private theorem SmoothAtSlice.flux_eq {i : ι} (hi : s.SmoothAtSlice i) (ho : IsOrthogonal s.ρ)
    {x : E4} (hx : x ∈ s.dom) :
    s.flux i x = ⟪s.lap₀ s.ρ s.q i x, s.q i x⟫ + ‖s.gradQ i x‖ ^ 2 := by
  rw [lap₀, sum_inner, FourComponents.norm_sq, ← Finset.sum_add_distrib]
  unfold flux
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← real_inner_self_eq_norm_sq]
  exact covariantDeriv_fderiv_inner hi.regularConnection (hi.ν_sec j) hi.q ho hx _

omit [HasInnerProduct (Lie G)] [FiniteDimensional ℝ (Lie G)] in
private theorem SmoothAtSlice.flux_bound {i : ι} (hi : s.SmoothAtSlice i) (ho : IsOrthogonal s.ρ)
    {x : E4} (hx : x ∈ s.dom)
    {M D : ℝ} (hM : ‖s.q i x‖ ≤ M) (hD : 0 ≤ D)
    (hd : ‖s.lap₀ s.ρ s.q i x‖ ≤ D * (1 + ‖s.w i x‖)) :
    (∀ j, |s.current i j x| ≤ max M (D*M) * ‖s.gradQ i x‖) ∧
    ‖s.gradQ i x‖ ^ 2 ≤ s.flux i x +
      max M (D*M) * (1 + ‖s.gradQ i x‖ + ‖s.electric i x‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  constructor
  · intro j
    rw [mul_comm]
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul (FourComponents.norm_proj_le (s.gradQ i x) j)
        (hM.trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _))
  rw [hi.flux_eq ho hx]
  suffices -⟪s.lap₀ s.ρ s.q i x, s.q i x⟫ ≤
      max M (D*M) * (1 + ‖s.gradQ i x‖ + ‖s.electric i x‖) by linarith only [this]
  calc
    _ ≤ ‖s.lap₀ s.ρ s.q i x‖ * ‖s.q i x‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm ..)
    _ ≤ (D * (1 + ‖s.w i x‖)) * M :=
      mul_le_mul hd hM (norm_nonneg _) (by positivity)
    _ = (D*M) * (1 + ‖s.w i x‖) := by ring
    _ ≤ _ :=
      mul_le_mul (le_max_right _ _)
        (by simpa only [add_assoc] using add_le_add_right (s.w_le i x) 1)
        (by positivity)
        (hM0.trans (le_max_left _ _))

private theorem interiorLpBound_grad (h : s.Regular) (hb : s.Bounds) (ht : s.LaplacianPolynomialGrowth) :
    InteriorLpBound s.l s.punctured s.r 2 (fun i x => ‖s.gradQ i x‖) := by
  apply caccioppoli (P := s.current) (e := fun i j => s.X j i)
    ((interiorLpBound_electric h hb).norm.weaken (by norm_num))
  · filter_upwards [h.eventually_smoothAtSlice] with i hi
    intro j
    exact ((hi.ν_sec j).contDiffOn_inner hi.q hb.qOrth).of_le (by simp)
  · filter_upwards [h.eventually_smoothAtSlice] with i hi
    intro j
    exact (hi.frame j).of_le (by simp)
  · exact interiorLpBound_frame h hb
  · exact interiorLpBound_frame_der h hb
  · intro r hr hrs
    obtain ⟨B, hB⟩ := hb.bdd r hr hrs
    obtain ⟨D, hD, hd⟩ := BootstrapData.PolynomialOrder.growth ht hb.bdd r hr hrs
    let M := max B 0
    have hm : 0 ≤ M := le_max_right ..
    refine ⟨max M (D*M), hm.trans (le_max_left ..), ?_⟩
    filter_upwards [h.eventually_smoothAtSlice, hB, hd] with i hi hBi hdi
    intro x hx
    exact hi.flux_bound hb.qOrth (region_mono hrs.le hx)
      ((hBi x hx).trans (le_max_left _ _)) hD (hdi x hx)

theorem interiorLpBound_w (h : s.Regular) (hb : s.Bounds) (ht : s.LaplacianPolynomialGrowth) :
    InteriorLpBound s.l s.punctured s.r 2 s.w :=
  ((interiorLpBound_grad h hb ht).add (interiorLpBound_electric h hb).norm).mono'
    (.of_forall fun i x _ => s.w_le i x)

/-! ### Feeding the bootstrap -/

theorem Regular.bootstrap (h : s.Regular) (hb : s.Bounds) (hs : s.SelfDualOrderZero)
    (ht : s.LaplacianPolynomialGrowth) :
    s.bg.BootstrapHypotheses s.e FourComponents.symbol where
  valid := h.valid
  bounded := hb.bdd
  grad := h.grad
  l2Bound := interiorLpBound_w h hb ht
  orth := FourComponents.orth (Pair.orth hb.qOrth hb.adOrth)
  eLim j := (h.frame j).smooth_limit
  eEv := eventually_all.2 fun j => (h.frame j).eventually_smooth
  close := hb.close
  cliff := FourComponents.symbol_clifford
  equiv := symbol_equiv s.ρ
  small := hb.small
  curvature := h.curvature_coord hs
  dirac := h.dirac hs ht

end DiracFamily

end Yamabe.Uhlenbeck.Estimates.DiracClosure

end

end

end OAI
