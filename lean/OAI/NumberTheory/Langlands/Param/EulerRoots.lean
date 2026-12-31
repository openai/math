module

public import OAI.NumberTheory.Langlands.Param.EulerPart
public import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.RootsBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Euler roots, unramified classification, Euler polynomials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Extensions

open WeilDegree

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  (P Q : Param (W × SU2)) (A B : Param W)

@[simp] theorem zero_notMem_eulerRoots : 0 ∉ P.eulerRoots :=
  zero_notMem_roots _ _

@[simp] theorem card_eulerRoots : P.eulerRoots.card = P.eulerPart.dim :=
  card_roots ..

theorem card_eulerRoots_le : P.eulerRoots.card ≤ P.dim :=
  P.card_eulerRoots.trans_le P.dim_eulerPart_le

theorem card_eulerRoots_eq : P.eulerRoots.card = P.dim ↔ P.Unramified := by
  rw [card_eulerRoots, dim_eulerPart_eq]

theorem card_eulerRoots_dual : P.dual.eulerRoots.card = P.eulerRoots.card := by simp

@[simp] theorem eulerRoots_zero : (0 : Param (W × SU2)).eulerRoots = 0 := by simp [eulerRoots]

@[simp] theorem eulerRoots_one : (1 : Param (W × SU2)).eulerRoots = {1} := by simp [eulerRoots]

@[simp] theorem eulerRoots_add : (P + Q).eulerRoots = P.eulerRoots + Q.eulerRoots := by
  simp [eulerRoots]

/-- The additive map for `eulerRoots`. -/
def eulerRootsHom : Param (W × SU2) →+ Multiset ℂ where
  toFun x := x.eulerRoots
  map_zero' := eulerRoots_zero ..
  map_add' _ _ := eulerRoots_add ..

@[simp] theorem eulerRootsHom_apply (x : Param (W × SU2)) : eulerRootsHom x = x.eulerRoots := rfl

@[simp] theorem eulerRoots_sum {ι : Type*} (s : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ s, p i).eulerRoots = ∑ i ∈ s, (p i).eulerRoots :=
  map_sum eulerRootsHom p s

@[simp] theorem eulerRoots_multiset_sum (s : Multiset (Param (W × SU2))) :
    s.sum.eulerRoots = (s.map (·.eulerRoots)).sum :=
  map_multiset_sum eulerRootsHom s

@[simp] theorem eulerRoots_nsmul (n : ℕ) (x : Param (W × SU2)) :
    (n • x).eulerRoots = n • x.eulerRoots :=
  map_nsmul eulerRootsHom n x

theorem roots_twist_frob (s : ℂ) :
    (A.twist s).roots (frob W)⁻¹ = (A.roots (frob W)⁻¹).map ((q W : ℂ) ^ (-s) * ·) := by
  rw [roots_twist, time_eq, Complex.cpow_def_of_ne_zero (cast_q_ne_zero W)]
  simp [mul_comm]

theorem eulerRoots_twist (s : ℂ) :
    (P.twist s).eulerRoots = P.eulerRoots.map ((q W : ℂ) ^ (-s) * ·) := by
  simp [eulerRoots, roots_twist_frob]

theorem eulerRoots_sp (h : ℕ) :
    (A.sp h).eulerRoots =
      ((A.fixed (inertia W)).roots (frob W)⁻¹).map ((q W : ℂ) ^ (- (h : ℂ) / 2) * ·) := by
  rw [eulerRoots, eulerPart_sp, roots_twist_frob, neg_div]

theorem eulerRoots_sp_zero :
    (A.sp 0).eulerRoots = (A.fixed (inertia W)).roots (frob W)⁻¹ := by
  rw [eulerRoots, eulerPart_sp_zero]

section Inertial

variable {A B}

theorem TrivialOn.char_eq_of_degree (ha : A.TrivialOn (inertia W))
    {g h : W} (e : deg g = deg h) : A.char g = A.char h := by
  have hd : g / h ∈ inertia W := by simp [e]
  simpa using ha.char_mul hd h

theorem TrivialOn.roots_eq_of_degree (ha : A.TrivialOn (inertia W))
    {g h : W} (e : deg g = deg h) : A.roots g = A.roots h := by
  have hd : A.rep.ρ (g / h) = 1 := ha (show g / h ∈ inertia W by simp [e])
  have he := congrArg (· * A.rep.ρ h) hd
  rw [← map_mul, div_mul_cancel, one_mul] at he
  exact congrArg (fun f : Module.End ℂ A.rep => f.charpoly.roots) he

theorem TrivialOn.char_of_frob (ha : A.TrivialOn (inertia W)) (g : W) :
    A.char g = (A.roots (frob W)⁻¹).zpowerSum (-deg g) := by
  rw [zpowerSum_roots]
  exact ha.char_eq_of_degree (by simp)

theorem TrivialOn.eq_of_roots (ha : A.TrivialOn (inertia W)) (hb : B.TrivialOn (inertia W))
    (hr : A.roots (frob W)⁻¹ = B.roots (frob W)⁻¹) : A = B := by
  ext
  rw [ha.char_of_frob, hb.char_of_frob, hr]

end Inertial

section Lines

variable (W)

/-- Unramified line with geometric Frobenius eigenvalue z; zero parameter for z = 0. -/
def unramLine (z : ℂ) : Param W :=
  if hz : z ≠ 0 then line
    { toFun := fun g => z ^ (-deg g)
      map_one' := by simp
      map_mul' := fun x y => by rw [deg_mul, neg_add, zpow_add₀ hz]
      continuous_toFun := (continuous_of_discreteTopology
        (f := fun n : ℤ => z ^ (-n))).comp continuous_deg }
  else 0

@[simp] theorem unramLine_zero : unramLine W 0 = 0 := by simp [unramLine]

variable {z : ℂ}

theorem char_unramLine (hz : z ≠ 0) (g : W) :
    (unramLine W z).char g = z ^ (-deg g) := by
  rw [unramLine, dite_eq_left hz]
  rfl

theorem dim_unramLine (hz : z ≠ 0) : (unramLine W z).dim = 1 := by
  rw [unramLine, dite_eq_left hz, dim_line]

theorem simple_unramLine (hz : z ≠ 0) : (unramLine W z).Simple :=
  simple_of_dim_one (dim_unramLine W hz)

theorem roots_unramLine (hz : z ≠ 0) :
    (unramLine W z).roots (frob W)⁻¹ = {z} := by
  rw [unramLine, dite_eq_left hz, roots_line]
  change ({z ^ (-deg (frob W)⁻¹)} : Multiset ℂ) = _
  simp

variable (z)

@[simp] theorem char_unramLine_frob :
    (unramLine W z).char (frob W)⁻¹ = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [char_unramLine W hz]

theorem unramLine_injective : Function.Injective (unramLine W) := by
  intro x y h
  rw [← char_unramLine_frob W x, h, char_unramLine_frob]

@[simp] theorem unramLine_one : unramLine W 1 = 1 := by
  ext
  simp [char_unramLine W one_ne_zero]

@[simp] theorem trivialOn_unramLine : (unramLine W z).TrivialOn (inertia W) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [trivialOn_iff_char]
  intro g hg
  rw [char_unramLine W hz, show deg g = 0 from hg, dim_unramLine W hz]
  simp

theorem unramLine_mul (x y : ℂ) :
    unramLine W (x*y) = unramLine W x * unramLine W y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  ext
  rw [char_mul, Pi.mul_apply, char_unramLine W hx, char_unramLine W hy,
    char_unramLine W (mul_ne_zero hx hy), mul_zpow]

@[simp] theorem dual_unramLine : (unramLine W z).dual = unramLine W z⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  ext
  simp [char_unramLine W hz, char_unramLine W (inv_ne_zero hz)]

theorem unramLine_q (s : ℂ) :
    unramLine W ((q W : ℂ) ^ s) = (1 : Param W).twist (-s) := by
  refine (trivialOn_unramLine ..).eq_of_roots (by simp) ?_
  have hn : (q W : ℂ) ^ s ≠ 0 := by rw [Complex.cpow_def_of_ne_zero (cast_q_ne_zero W)]; exact Complex.exp_ne_zero _
  rw [roots_unramLine W hn, roots_twist_frob]
  simp

theorem roots_sum_unramLine (r : Multiset ℂ) (hr : 0 ∉ r) :
    (r.map (unramLine W)).sum.roots (frob W)⁻¹ = r := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons x r ih =>
    obtain ⟨hx, hr⟩ : 0 ≠ x ∧ 0 ∉ r := by simpa using hr
    rw [Multiset.map_cons, Multiset.sum_cons, roots_add, roots_unramLine W (Ne.symm hx), ih hr]
    simp

end Lines

variable {A}

theorem TrivialOn.sum_unramLine (ha : A.TrivialOn (inertia W)) :
    ((A.roots (frob W)⁻¹).map (unramLine W)).sum = A :=
  TrivialOn.eq_of_roots (by simp) ha (roots_sum_unramLine _ _ (zero_notMem_roots _ _))

theorem TrivialOn.factors_eq (ha : A.TrivialOn (inertia W)) :
    A.factors = (A.roots (frob W)⁻¹).map (unramLine W) := by
  refine Param.factors_eq _ ?_ ha.sum_unramLine
  intro X hx
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
  exact simple_unramLine W (by rintro rfl; exact A.zero_notMem_roots _ hz)

theorem TrivialOn.count_roots (ha : A.TrivialOn (inertia W)) (z : ℂ) :
    (A.roots (frob W)⁻¹).count z = (unramLine W z).mult A := by
  classical
  rw [mult_eq_count, ha.factors_eq]
  exact (Multiset.count_map_eq_count' _ _ (unramLine_injective W) _).symm

theorem Simple.exists_unramLine (hs : A.Simple) (ha : A.TrivialOn (inertia W)) :
    ∃ z, z ≠ 0 ∧ A = unramLine W z := by
  have hm : A ∈ A.factors := hs.mem_factors.mpr le_rfl
  rw [ha.factors_eq] at hm
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.mp hm
  exact ⟨z, by rintro rfl; exact A.zero_notMem_roots _ hz, e.symm⟩

theorem Simple.dim_of_trivialOn_inertia (hs : A.Simple) (ha : A.TrivialOn (inertia W)) :
    A.dim = 1 := by
  obtain ⟨_, hz, rfl⟩ := hs.exists_unramLine ha
  exact dim_unramLine W hz

theorem eulerRoots_of_frob (g : W) (hg : deg g = -1) :
    P.eulerRoots = P.eulerPart.roots g :=
  P.trivialOn_eulerPart.roots_eq_of_degree (by simp [hg])

theorem sum_eulerRoots_unramLine :
    (P.eulerRoots.map (unramLine W)).sum = P.eulerPart :=
  P.trivialOn_eulerPart.sum_unramLine

theorem eulerRoots_eq_iff :
    P.eulerRoots = Q.eulerRoots ↔ P.eulerPart = Q.eulerPart :=
  ⟨P.trivialOn_eulerPart.eq_of_roots Q.trivialOn_eulerPart,
    congrArg (fun A : Param W => A.roots (frob W)⁻¹)⟩

theorem count_eulerRoots (z : ℂ) :
    P.eulerRoots.count z = (unramLine W z).mult P.kerPart := by
  classical
  rw [eulerRoots, P.trivialOn_eulerPart.count_roots, eulerPart, mult_eq_count,
    factors_fixed, Multiset.count_filter, mult_eq_count]
  simp

namespace Unramified

variable {P Q}

theorem eulerRoots_mul (hp : P.Unramified) (Q : Param (W × SU2)) :
    (P * Q).eulerRoots = P.eulerRoots.tensor Q.eulerRoots := by
  rw [eulerRoots, hp.eulerPart_mul, roots_mul]
  rfl

theorem eulerRoots_eq (hp : P.Unramified) (g : W) (hg : deg g = -1) (u : SU2) :
    P.eulerRoots = P.roots (g, u) := by
  obtain ⟨A, ha, rfl⟩ := (unramified_iff _).mp hp
  rw [eulerRoots_of_frob _ g hg, eulerPart_sp_zero, ha.fixed, sp_zero, roots_comp]
  rfl

theorem eulerRoots_frob (hp : P.Unramified) :
    P.eulerRoots = P.roots ((frob W)⁻¹, 1) :=
  hp.eulerRoots_eq _ (by simp) 1

theorem eq_of_eulerRoots (hp : P.Unramified) (hq : Q.Unramified)
    (hr : P.eulerRoots = Q.eulerRoots) : P = Q := by
  have h := (eulerRoots_eq_iff _ _).mp hr
  rw [hp.eulerPart_eq, hq.eulerPart_eq] at h
  rw [← hp.sp_weilPart, h, hq.sp_weilPart]

theorem eulerRoots_dual (hp : P.Unramified) :
    P.dual.eulerRoots = P.eulerRoots.map (·⁻¹) := by
  rw [hp.dual.eulerRoots_frob, roots_dual, hp.eulerRoots_frob]

end Unramified

/-! ### Euler polynomial -/

open _root_.Polynomial

theorem euler_eq :
    P.euler = (P.eulerRoots.map (1 - C · * X)).prod :=
  FRep.euler_eq ..

theorem eval_euler (x : ℂ) :
    P.euler.eval x = (P.eulerRoots.map (1 - · * x)).prod := by
  rw [euler_eq, ← coe_evalRingHom, map_multiset_prod]
  simp

@[simp] theorem natDegree_euler : P.euler.natDegree = P.eulerPart.dim :=
  FRep.natDegree_euler ..

@[simp] theorem coeff_zero_euler : P.euler.coeff 0 = 1 :=
  FRep.coeff_euler_zero ..

@[simp] theorem euler_ne_zero : P.euler ≠ 0 := by
  intro h
  have := P.coeff_zero_euler
  simp [h] at this

theorem reverse_euler_roots : P.euler.reverse.roots = P.eulerRoots := by
  rw [euler, FRep.reverse_euler]
  rfl

theorem euler_eq_iff : P.euler = Q.euler ↔ P.eulerRoots = Q.eulerRoots :=
  ⟨fun h => by rw [← reverse_euler_roots, h, reverse_euler_roots],
    fun h => by rw [euler_eq, h, ← euler_eq]⟩

@[simp] theorem euler_zero : (0 : Param (W × SU2)).euler = 1 := by simp [euler_eq]

@[simp] theorem euler_one : (1 : Param (W × SU2)).euler = 1 - X := by simp [euler_eq]

@[simp] theorem euler_add : (P + Q).euler = P.euler * Q.euler := by simp [euler_eq]

theorem euler_multiset_sum (t : Multiset (Param (W × SU2))) :
    t.sum.euler = (t.map euler).prod := by
  induction t using Multiset.induction_on <;> simp [*]

theorem euler_sum {ι : Type*} (t : Finset ι) (p : ι → Param (W × SU2)) :
    (∑ i ∈ t, p i).euler = ∏ i ∈ t, (p i).euler := by
  classical
  induction t using Finset.induction_on <;> simp [*]

theorem euler_twist (s : ℂ) :
    (P.twist s).euler = P.euler.comp (C ((q W : ℂ) ^ (-s)) * X) := by
  apply Polynomial.funext
  intro x
  rw [eval_comp, eval_euler, eval_euler, eulerRoots_twist, Multiset.map_map]
  simp [mul_assoc, mul_left_comm]

end OAI.NumberTheory.Langlands.Param
