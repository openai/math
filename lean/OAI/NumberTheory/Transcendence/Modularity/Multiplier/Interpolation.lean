module

public import OAI.NumberTheory.Transcendence.Modularity.Multiplier.Orders
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.SumFourSquares

/-!
# Interpolation construction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Multiplier

open Nat (Primes)
open UpperHalfPlane
open scoped MatrixGroups
open MixedTate.Elliptic MixedTate.Elliptic.MCurve
open ModularForm
open scoped Matrix Manifold

variable {p : Primes} {N : ℕ} [NeZero N]

abbrev Rows (N : ℕ) := {v : Row N // v ≠ 0}

variable (N) in
theorem card_rows : Fintype.card (Rows N) = N^2 - 1 := by
  simp [Rows, Row, Fintype.card_subtype_compl, ZMod.card]

def x (v : Rows N) := X v.val

def nodes (N : ℕ) [NeZero N] : Finset (ℍ → ℂ) := Set.finite_range (x (N:=N)) |>.toFinset

theorem mem_nodes {y : ℍ → ℂ} : y ∈ nodes N ↔ ∃ v : Rows N, x v = y :=
  Set.Finite.mem_toFinset _

theorem x_mem (v : Rows N) : x v ∈ nodes N := mem_nodes.mpr ⟨v,rfl⟩

instance instNegRows : Neg (Rows N) := ⟨fun v => ⟨-v.val,neg_ne_zero.mpr v.property⟩⟩

variable {v w : Rows N}

theorem x_eq : x v = x w ↔ v = w ∨ v = -w := by
  rw [Subtype.ext_iff,Subtype.ext_iff, show (-w).val = -w.val by rfl, eq_neg_iff_add_eq_zero,
    funext_iff]
  simp only [x,X,torsionX_eq v.property w.property, forall_const]

theorem nodes_inj (z : ℍ) : Set.InjOn (fun y => y z) (nodes N : Set (ℍ → ℂ)) := by
  intro a ha b hb eq
  obtain ⟨v,rfl⟩ := mem_nodes.mp ha
  obtain ⟨w,rfl⟩ := mem_nodes.mp hb
  ext u
  exact (torsionX_eq v.property w.property u).mpr ((torsionX_eq v.property w.property z).mp eq)

open scoped Classical

theorem sum_rows (hn : Odd N) {R : Type*} [Semiring R] (F : (ℍ → ℂ) → R) :
    ∑ v : Rows N, F (x v) = 2 * ∑ y ∈ nodes N, F y := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun (v : Rows N) _ => x_mem v), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨v,rfl⟩ := mem_nodes.mp hy
  have h : v ≠ -v := by
    intro he
    apply v.property
    ext i
    by_contra hx
    exact ZMod.ne_neg_self hn hx (congrArg (fun v : Rows N => v.val i) he)
  rw [show Finset.univ.filter (fun w => x w = x v) = {v,-v} by ext; simp [x_eq],
    Finset.sum_pair h, x_eq.mpr (.inr rfl), two_mul]

def m (N : ℕ) [NeZero N] := (nodes N).card - 1

theorem m_spec (hn : Odd N) (big : 2 < N) :
    0 < m N ∧ (nodes N).card = m N + 1 ∧ N^2 = 2*m N + 3 := by
  have h := sum_rows hn (fun _ => (1:ℕ))
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,card_rows] at h
  have : 9 ≤ N^2 := pow_le_pow_left₀ (by decide) (show 3 ≤ N from big) 2
  unfold m; omega

omit [NeZero N] in section

def act (a : GL (Fin 2) (ZMod N)) (v : Rows N) : Rows N :=
  ⟨v.val ᵥ* a.val, by
    intro he
    apply v.property
    simpa [Matrix.vecMul_vecMul] using congrArg (· ᵥ* a⁻¹.val) he⟩

@[simp] theorem act_one (v : Rows N) : act 1 v = v := by simp [act]

theorem act_mul (a b : GL (Fin 2) (ZMod N)) (v : Rows N) :
    act (a*b) v = act b (act a v) :=
  Subtype.ext (Matrix.vecMul_vecMul v.val a.val b.val).symm

def perm (a : GL (Fin 2) (ZMod N)) : Equiv.Perm (Rows N) where
  toFun := act a
  invFun := act a⁻¹
  left_inv v := by rw [← act_mul,mul_inv_cancel,act_one]
  right_inv v := by rw [← act_mul,inv_mul_cancel,act_one]

end

def turn (γ : SL(2, ℤ)) : Equiv.Perm (Rows N) :=
  perm (MixedTate.Modular.red N γ).toGL

theorem slash_x (v : Rows N) (γ : SL(2, ℤ)) :
    x v ∣[(2:ℤ)] γ = x (turn γ v) :=
  slash_torsion (.inl rfl) _ _

/-! ## Interpolation denominator -/

def d (N : ℕ) [NeZero N] (a : ℍ → ℂ) :=
  ∏ y ∈ (nodes N).erase a, (a - y)

theorem d_ne (v : Rows N) (z : ℍ) : d N (x v) z ≠ 0 := by
  rw [d, Finset.prod_apply]
  refine Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr fun e => ?_
  rw [Finset.mem_erase] at hy
  exact hy.1 (nodes_inj z hy.2 (x_mem v) e.symm)

def slashEquiv (k : ℤ) (γ : SL(2, ℤ)) : Equiv.Perm (ℍ → ℂ) where
  toFun a := a ∣[k] γ
  invFun a := a ∣[k] γ⁻¹
  left_inv _ := by beta_reduce; rw [← SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one]
  right_inv _ := by beta_reduce; rw [← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one]

theorem slash_nodes (a : ℍ → ℂ) (γ : SL(2, ℤ)) :
    a ∈ nodes N ↔ slashEquiv 2 γ a ∈ nodes N := by
  simp only [mem_nodes]
  refine (turn γ).exists_congr ?_
  intro v
  rw [← slash_x]
  exact (slashEquiv 2 γ).injective.eq_iff.symm

theorem slash_prod {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) :
    (∏ i ∈ s, f i) ∣[k*s.card] γ = ∏ i ∈ s, f i ∣[k] γ := by
  induction s using Finset.induction_on with
  | empty => simpa using one_slash γ
  | insert _ _ h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h, Finset.card_insert_of_notMem h, Nat.cast_add,
      Nat.cast_one, mul_add, mul_one, add_comm, mul_slash_SL2, ih]

theorem slash_sub (f g : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) :
    (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  simp only [sub_eq_add_neg,SlashAction.add_slash,SlashAction.neg_slash]

theorem card_erase (v : Rows N) : ((nodes N).erase (x v)).card = m N :=
  Finset.card_erase_of_mem (x_mem v)

theorem slash_d (v : Rows N) (γ : SL(2, ℤ)) :
    d N (x v) ∣[(2:ℤ)*m N] γ = d N (x (turn γ v)) := by
  rw [← card_erase v, d, slash_prod, d, ← slash_x]
  refine Finset.prod_equiv (slashEquiv 2 γ) (fun i => ?_) (fun _ _ => slash_sub ..)
  simp only [Finset.mem_erase]
  exact and_congr ((slashEquiv 2 γ).injective.eq_iff.not.symm) (slash_nodes ..)

theorem holo_x [Weighted] (v : Rows N) : MDiff (x v) := holo_torsion _ v.property

theorem holo_d [Weighted] (v : Rows N) : MDiff (d N (x v)) := by
  refine MDifferentiable.prod fun y hy => (holo_x v).sub ?_
  obtain ⟨w,rfl⟩ := mem_nodes.mp (Finset.mem_erase.mp hy).2
  exact holo_x w

def tNode (N : ℕ) [NeZero N] (a : ℍ → ℂ) : ℚ :=
  if h : a ∈ nodes N then t (mem_nodes.mp h).choose.val else 0

theorem tNode_x (v : Rows N) : tNode N (x v) = t v.val := by
  rw [tNode,dite_eq_left (x_mem v)]
  rcases x_eq.mp (mem_nodes.mp (x_mem v)).choose_spec with e|e
  · rw [e]
  · rw [e]; exact t_neg _

def cost (v : Rows N) : ℚ :=
  ∑ y ∈ (nodes N).erase (x v), min (t v.val) (tNode N y)

theorem cost_le (v : Rows N) : cost v ≤ m N * t v.val := by
  rw [← card_erase v, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => min_le_left ..

def grid (N : ℕ) [NeZero N] (a : ℚ) : ℚ :=
  ∑ v : Rows N, min a (t v.val)

theorem cost_spec (hn : Odd N) (v : Rows N) :
    cost v + t v.val = grid N (t v.val) / 2 := by
  have h := sum_rows hn (fun y => min (t v.val) (tNode N y))
  rw [← Finset.sum_erase_add _ _ (x_mem v)] at h
  simp only [tNode_x,min_self] at h
  rw [grid,h,cost]
  ring

theorem Clean.d_inv [Weighted] (hN : p.val.Coprime N) (hn : Odd N) (v : Rows N) :
    Clean p (-cost v) (d N (x v))⁻¹ := by
  rw [d, cost, ← Finset.sum_neg_distrib, ← Finset.prod_inv_distrib]
  refine Clean.prod fun y hy => ?_
  obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
  obtain ⟨w,rfl⟩ := mem_nodes.mp hy
  rw [tNode_x]
  exact Clean.invDiff hN hn v.property w.property (Ne.symm hne)

/-! ## Interpolation numerators -/

/-- The desired collection of modular forms. -/
structure Family (p : Primes) (k : ℕ) (H : ℍ → ℂ) (f : Rows N → ℍ → ℂ) : Prop where
  holo (v : Rows N) : MDiff (f v)
  slash (v : Rows N) (γ : SL(2, ℤ)) : f v ∣[(k:ℤ)] γ = f (turn γ v)
  clean (v : Rows N) : Clean p 0 (f v)
  sum : ∑ v, f v = 2 * H

def HasNum (p : Primes) (D k : ℕ) (H : ℍ → ℂ) (r : Rows N → ℚ) : Prop :=
  ∃ f : Rows N → ℍ → ℂ,
    (∀ v, MDiff (f v)) ∧
    (∀ v (γ : SL(2, ℤ)), f v ∣[(k:ℤ)+2*D] γ = f (turn γ v)) ∧
    (∀ v, Clean p (r v) (f v)) ∧
    ∀ z, ∃ P : Polynomial ℂ, P.natDegree ≤ D ∧ P.coeff D = H z ∧
      ∀ v, P.eval (x v z) = f v z

namespace HasNum

variable {D k E l : ℕ} {H K : ℍ → ℂ} {r s : Rows N → ℚ}

/-- Dividing the numerator by the interpolation denominator gives
integral modular forms with desired sum. -/
theorem interpolate [Weighted] (hN : p.val.Coprime N) (hn : Odd N) (big : 2 < N)
    (h : HasNum p (m N) k H r) (hr : ∀ v, cost v ≤ r v) :
    ∃ f : Rows N → ℍ → ℂ, Family p k H f := by
  obtain ⟨g,holo,slash,clean,poly⟩ := h
  refine ⟨fun v => g v / d N (x v), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro v
    rw [div_eq_mul_inv]
    exact (holo v).mul ((holo_d v).inv (d_ne v))
  · intro v γ
    rw [← add_sub_cancel_right (k:ℤ) (2 * m N), div_slash_SL2, slash, slash_d]
  · intro v
    rw [div_eq_mul_inv]
    exact ((clean v).mul (Clean.d_inv hN hn v)).mono (by linarith [hr v])
  ext z
  obtain ⟨P,hP,coeff,eval⟩ := poly z
  have deg : P.degree < (nodes N).card :=
    lt_of_le_of_lt (P.degree_le_natDegree.trans (by exact_mod_cast hP))
      (show (m N : WithBot ℕ) < _ by rw [(m_spec hn big).2.1]; exact_mod_cast Nat.lt_succ_self _)
  have L := Lagrange.coeff_eq_sum (nodes_inj (N:=N) z) deg
  simp only [Finset.sum_apply, Pi.div_apply, Pi.mul_apply, Pi.ofNat_apply, ← eval]
  rw [← coeff,m,L,sum_rows hn (fun y => P.eval (y z) / d N y z)]
  simp [d]

omit [NeZero N] in section
theorem mul (h : HasNum p D k H r) (g : HasNum p E l K s) :
    HasNum p (D+E) (k+l) (H*K) (fun v => r v + s v) := by
  obtain ⟨f,hf,sl₁,c₁,P⟩ := h
  obtain ⟨g,hg,sl₂,c₂,Q⟩ := g
  refine ⟨fun v => f v * g v, fun v => (hf v).mul (hg v), ?_, fun v => (c₁ v).mul (c₂ v),
    fun z => ?_⟩
  · intro v γ
    rw [Nat.cast_add,Nat.cast_add,mul_add,add_add_add_comm,mul_slash_SL2,sl₁,sl₂]
  obtain ⟨P,hP,p₁,p₂⟩ := P z
  obtain ⟨Q,hQ,q₁,q₂⟩ := Q z
  exact ⟨P*Q, Polynomial.natDegree_mul_le.trans (add_le_add hP hQ),
    by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hP hQ,p₁,q₁]; rfl,
    by simp [p₂,q₂]⟩

theorem fixed {a : ℚ} (h : Weak 1 k H) (c : Clean p a H) :
    HasNum p 0 k H (fun _ : Rows N => a) :=
  ⟨fun _ => H, fun _ => h.holo, fun _ γ => by simpa using h.slash_level_one γ,
    fun _ => c, fun z => ⟨.C (H z),by simp,by simp,by simp⟩⟩

variable (p N)

theorem discr : HasNum p 0 12 discriminant (fun _ : Rows N => 1) :=
  fixed weakD (.discr _)

theorem one : HasNum p 0 0 1 (fun _ : Rows N => 0) :=
  fixed .one .one

theorem weak_const (c : ℂ) : Weak 1 0 (fun _ => c) := by
  convert Weak.one.smul c using 1
  ext; simp

theorem twelve : HasNum p 0 0 12 (fun _ : Rows N => 0) :=
  fixed (weak_const 12) (.const (show Integral p (12:ℂ) from by simpa using Integral.natCast p 12))

variable {p N}

theorem pow (h : HasNum p D k H r) (n : ℕ) :
    HasNum p (D*n) (k*n) (H^n) (fun v => n*r v) := by
  induction n with
  | zero => simpa using one p N
  | succ n ih =>
    simpa only [Nat.mul_succ, pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

theorem mono (h : HasNum p D k H r) (le : ∀ v, s v ≤ r v) : HasNum p D k H s := by
  obtain ⟨f,hf,sl,c,P⟩ := h
  exact ⟨f,hf,sl,fun v => (c v).mono (le v),P⟩

end

variable [Weighted]

open Polynomial (C)

theorem lin (h : Weak 1 k H) (g : Weak 1 ((k:ℤ)+2) K)
    (c : ∀ v, Clean p (r v) (H * x v - K)) :
    HasNum p 1 k H r := by
  refine ⟨_, fun v => (h.holo.mul (holo_x v)).sub g.holo, ?_, c, ?_⟩
  · intro v γ
    rw [Nat.cast_one,mul_one,slash_sub,mul_slash_SL2,h.slash_level_one,g.slash_level_one,slash_x]
  intro z
  refine ⟨C (H z) * Polynomial.X - C (K z),
    Polynomial.natDegree_sub_le _ _ |>.trans (max_le
      ((Polynomial.natDegree_C_mul_le ..).trans (by simp)) (by simp)), by simp, by simp⟩

theorem small (hN : p.val.Coprime N) :
    HasNum p 1 0 12 (fun _ : Rows N => 0) := by
  refine lin (weak_const _) .zero fun v => ?_
  rw [sub_zero]
  exact Clean.small hN v.property

theorem eis (hN : p.val.Coprime N) :
    HasNum p 1 4 E₄ (fun v : Rows N => t v.val) :=
  lin (weak_level_one E₄) ((weak_level_one E₆).smul _) (fun v => Clean.eis hN v.property)

theorem factors {M : ℕ} [NeZero M] (hN : p.val.Coprime N) (hM : p.val.Coprime M) :
    HasNum p (M^2-1) 0 1 (fun v : Rows N => grid M (t v.val)) := by
  rw [← card_rows M, ← Finset.card_univ]
  refine ⟨fun v => ∏ w : Rows M, (x v - x w),
    fun v => MDifferentiable.prod fun w _ => (holo_x v).sub (holo_x w), ?_,
    fun v => Clean.prod fun w _ => Clean.diff hN hM v.property w.property,
    fun z => ?_⟩
  · intro v γ
    rw [Nat.cast_zero,zero_add,slash_prod]
    exact Fintype.prod_equiv (turn γ) _ _ fun w => by rw [slash_sub,slash_x,slash_x]
  let f (w : Rows M) := Polynomial.X - C (x w z)
  have h (w) : (f w).natDegree = 1 := Polynomial.natDegree_X_sub_C _
  refine ⟨∏ w, f w, (Polynomial.natDegree_prod_le ..).trans (by simp [h]), ?_,
    by simp [Polynomial.eval_prod,f]⟩
  simpa [f] using Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ) f 1
    (fun w _ => (h w).le)

theorem eis_family (hN : p.val.Coprime N) (hn : Odd N) (big : 2 < N) :
    ∃ f : Rows N → ℍ → ℂ, Family p (4*m N) (⇑E₄ ^ m N) f := by
  have h := (eis hN).pow (m N)
  rw [one_mul] at h
  exact interpolate hN hn big h cost_le

end HasNum

/-! ## The grid estimate -/

def ramp (n : ℕ) (u : ℚ) :=
  ∑ i ∈ Finset.range n, (max (u-i) 0 + max (u-(i+1)) 0)

theorem ramp_small (n : ℕ) {u : ℚ} (hu : u ≤ 0) : ramp n u = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have : 0 ≤ (i:ℚ) := by positivity
    rw [max_eq_right (by linarith),max_eq_right (by linarith),add_zero]

theorem ramp_succ (n : ℕ) {u : ℚ} (hu : 0 ≤ u) :
    ramp (n+1) u = ramp n (u-1) + (u + max (u-1) 0) := by
  rw [ramp,Finset.sum_range_succ',Nat.cast_zero,sub_zero,max_eq_left hu,zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring_nf

theorem ramp_est (n : ℕ) {u : ℚ} (hu : 0 ≤ u) (hn : u ≤ n) :
    |ramp n u - u^2| ≤ 1 := by
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero] at hn
    rw [hu.antisymm hn |>.symm]
    simp [ramp]
  | succ n ih =>
    rw [ramp_succ n hu]
    rcases le_total 0 (u-1) with h|h
    · rw [max_eq_left h]
      convert ih h (by push_cast at hn; linarith) using 2
      ring
    · rw [max_eq_right h,ramp_small _ h,abs_le]
      constructor <;> nlinarith


variable {a : ℚ}

theorem grid_eq (ha : 0 ≤ a) :
    grid N a = ∑ i : ZMod N, N * min a (angle i) :=
  calc
    _ = ∑ v : Row N, min a (angle (v 0)) := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ 0,Pi.zero_apply,angle_zero,min_eq_right ha,zero_add]
      rfl
    _ = ∑ v : ZMod N × ZMod N, min a (angle v.1) :=
      Fintype.sum_equiv (piFinTwoEquiv (fun _ => ZMod N)) _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [ZMod.card]

private theorem max_id (n u i : ℚ) (h : u ≤ n/2) :
    min u (min i (n-i)) = u - (max (u-i) 0 + max (u-(n-i)) 0) := by
  grind

private theorem grid_ramp (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    grid N a = N * (N*a) - ramp N (N*a) := by
  have hN := NeZero.pos N
  have : 0 < (N:ℚ) := by positivity
  rw [grid_eq ha,ramp, Finset.sum_add_distrib, ← Finset.sum_range_reflect
    (fun i : ℕ => max ((N:ℚ)*a-(i+1)) 0) N,
    ← Finset.sum_add_distrib,
    show (N:ℚ) * (N*a) = ∑ _i ∈ Finset.range N, (N:ℚ)*a by simp, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij' (fun i _ => i.val) (fun i _ => i)
    (fun i _ => Finset.mem_range.mpr (ZMod.val_lt i))
    (fun _ _ => Finset.mem_univ _) (fun i _ => ZMod.natCast_zmod_val i)
    (fun _ h => ZMod.val_natCast_of_lt (Finset.mem_range.mp h)) (fun i _ => ?_)
  have := ZMod.val_lt i
  rw [angle, mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity),
    mul_sub, mul_one, mul_div_cancel₀ _ (by positivity),
    Nat.cast_sub (by omega),Nat.cast_sub hN,Nat.cast_one,sub_right_comm (N:ℚ) 1,
    sub_add_cancel,max_id _ _ _ (by nlinarith)]

def mainTerm (a : ℚ) := a*(1-a)

theorem grid_est (N : ℕ) [NeZero N] (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    |grid N a - (N:ℚ)^2 * mainTerm a| ≤ 1 := by
  rw [grid_ramp ha hb, mainTerm, abs_sub_comm]
  convert ramp_est N (u:=(N:ℚ)*a) (by positivity)
    (mul_le_of_le_one_right (by positivity) (by linarith)) using 2
  ring

theorem range_main (v : Rows N) :
    0 ≤ mainTerm (t v.val) ∧ mainTerm (t v.val) ≤ 1 := by
  have := t_nonneg v.val
  have := t_le_half v.val
  unfold mainTerm
  constructor <;> nlinarith

/-! ## Seeding the discriminant trace by sums of four squares -/

def Seed (p : Primes) (N d c : ℕ) : Prop :=
  HasNum p d 0 (12^c) (fun v : Rows N => d * mainTerm (t v.val) - c)

namespace Seed

omit [NeZero N] in
theorem add {d e c b} (h : Seed p N d c) (g : Seed p N e b) :
    Seed p N (d+e) (c+b) := by
  unfold Seed
  simpa only [zero_add,pow_add,Nat.cast_add,add_mul,add_sub_add_comm] using HasNum.mul h g

omit [NeZero N] in
theorem blank (p : Primes) (N c : ℕ) : Seed p N 0 c := by
  have h := (HasNum.twelve p N).pow c
  rw [zero_mul] at h
  exact h.mono (by simp)

variable [Weighted] (hN : p.val.Coprime N)
include hN

theorem any {d c : ℕ} (h : d ≤ c) : Seed p N d c := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  apply Seed.add (e:=0) _ (blank ..)
  have g := (HasNum.small hN).pow d
  rw [one_mul,zero_mul] at g
  refine g.mono fun v => ?_
  rw [mul_zero,sub_nonpos]
  exact mul_le_of_le_one_right (by positivity) (range_main v).2

theorem unit {M : ℕ} (hM : p.val.Coprime M) : Seed p N (M^2-1) 1 := by
  have : NeZero M := ⟨by rintro rfl; simp [p.property.ne_one] at hM⟩
  have gp := NeZero.pos M
  have g := (HasNum.twelve p N).mul (HasNum.factors hN hM)
  simp only [zero_add,mul_one] at g
  rw [Seed,pow_one]
  refine g.mono fun v => ?_
  have h := (abs_le.mp (grid_est M (t_nonneg v.val) (t_le_half v.val))).1
  rw [Nat.cast_sub (Nat.one_le_pow _ _ gp),Nat.cast_one,Nat.cast_pow]
  linarith [(range_main v).1]

theorem square (n : ℕ) : Seed p N (2*p.val^2*n^2) 2 := by
  cases n with
  | zero => simpa using blank p N 2
  | succ n =>
    have hp := p.property.one_lt
    have h1 : p.val.Coprime (1+p.val*(n+1)) := by rw [Nat.coprime_add_mul_left_right]; simp
    have h2 : p.val.Coprime (p.val-1+p.val*n) := by
      rw [Nat.coprime_add_mul_left_right]
      exact (p.property.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    convert (unit hN h1).add (unit hN h2) using 1
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hp
    rw [hq,show 1+1+q-1=1+q by omega]
    ring_nf
    omega

theorem block (n : ℕ) : Seed p N (2*p.val^2*n) 8 := by
  obtain ⟨a,b,c,d,rfl⟩ := Nat.sum_four_squares n
  rw [mul_add,mul_add,mul_add]
  exact (((square hN a).add (square hN b)).add (square hN c)).add (square hN d)

end Seed

def C (p : Primes) : ℕ := 2*p.val^2 + 8

def D (p : Primes) : ℕ := C p + 2

theorem seed [Weighted] (hN : p.val.Coprime N) (n : ℕ) : Seed p N n (C p) := by
  rw [← Nat.mod_add_div n (2*p.val^2)]
  exact (Seed.any hN (Nat.mod_lt _ (by have := p.property.pos; positivity)).le).add
    (Seed.block hN _)

theorem cost_bound (hn : Odd N) (big : 2 < N) (v : Rows N) :
    cost v ≤ m N * mainTerm (t v.val) + 2 := by
  have hv := t_nonneg v.val
  have h := (abs_le.mp (grid_est N hv (t_le_half v.val))).2
  rw [show (N:ℚ)^2 = 2*m N+3 by exact_mod_cast (m_spec hn big).2.2] at h
  linarith [cost_spec hn v, (range_main v).2]

theorem discr_family [Weighted] (hN : p.val.Coprime N) (hn : Odd N) (big : 2 < N) :
    ∃ f : Rows N → ℍ → ℂ, Family p (12*D p) (12^C p * discriminant ^ D p) f := by
  have h := HasNum.mul (seed hN (m N)) ((HasNum.discr p N).pow (D p))
  simp only [zero_mul, add_zero, zero_add, mul_one] at h
  refine HasNum.interpolate hN hn big h fun v => (cost_bound hn big v).trans ?_
  rw [D,Nat.cast_add,Nat.cast_ofNat]
  linarith

end OAI.NumberTheory.Transcendence.Modularity.Multiplier
