module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cochar
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi

@[expose] public section
noncomputable section

/-!
# Recutting the diagonal path

Paper 4 §48 and Paper 5 pulses. Abstract commutative group identities.
By the end of the string with step factors `v`, the frame has moved
from `F x` to `x`. Turning leg `i` forward through a period takes
`v i` to `F (v i)`, and the endpoint in the new order to `x / v i`.

`recut` gives all endpoints for all re-cuttings. This subsumes all vertices
and Frobenius shifts (by turning the remaining legs and adding a common turn).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

variable {G H Leg : Type} [CommGroup G] [CommGroup H] (F : MulAut G) (v : Leg → G)

def turn (k : Leg → ℤ) (i : Leg) : G := (F ^ k i) (v i)

variable [Fintype Leg] (x : G)

/-- Closing equation. -/
def Closed : Prop := F x * (∏ i, v i) = x

def recut (k : Leg → ℤ) : G :=
  x / ∏ i, oprod (fun t => (F ^ t) (v i)) (k i)

open Classical in
/-- Vertex after passing `s`. -/
def vertex (s : Finset Leg) : G := x / ∏ i ∈ sᶜ, v i

open Classical in
/-- Turning all legs after vertex. -/
def pending (s : Finset Leg) : Leg → ℤ := fun i => if i ∈ s then 0 else 1

@[simp] lemma recut_zero : recut F v x 0 = x := by simp [recut]

lemma recut_add (k l : Leg → ℤ) :
    recut F v x (k+l) = recut F (turn F v k) (recut F v x k) l := by
  unfold recut
  rw [div_div, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.add_apply, oprod_add]; congr 2
  funext t
  rw [add_comm,zpow_add]; rfl

@[to_additive (attr := simp) osum_one]
lemma oprod_one (f : ℤ → G) : oprod f 1 = f 0 := by simpa using oprod_add_one f 0

lemma vertex_eq_recut (s : Finset Leg) : vertex v x s = recut F v x (pending s) := by
  classical
  unfold vertex recut
  rw [show sᶜ = Finset.univ.filter (· ∉ s) by ext; simp, Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [pending,h]

@[simp] lemma vertex_final : vertex v x Finset.univ = x := by
  classical
  simp [vertex]

lemma Closed.vertex_start {F : MulAut G} {x v} (h : Closed F (v : Leg → G) x) :
    vertex v x ∅ = F x := by
  classical
  simpa [vertex] using (eq_div_iff_mul_eq'.mpr h).symm

theorem vertex_insert {i : Leg} {s s' : Finset Leg} (hi : i ∉ s)
    (hs : ∀ j, j ∈ s' ↔ j = i ∨ j ∈ s) :
    vertex v x s' = vertex v x s * v i := by
  classical
  obtain rfl : s' = insert i s := by ext; simp [hs]
  unfold vertex
  rw [show sᶜ = insert i (insert i s)ᶜ by ext j; by_cases j=i <;> simp_all,
    Finset.prod_insert (by simp), mul_comm (v i), ← div_div, div_mul_cancel]

theorem map_recut (k : Leg → ℤ) (g : G →* H) (F' : MulAut H) (he : ∀ y, g (F y) = F' (g y)) :
    g (recut F v x k) = recut F' (g ∘ v) (g x) k := by
  unfold recut
  rw [map_div,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [map_oprod]; congr 1
  funext t
  induction t using int_ind with
  | zero => simp
  | succ t =>
    rw [add_comm,zpow_add,zpow_add,zpow_one,zpow_one,MulAut.mul_apply,MulAut.mul_apply,he,F'.injective.eq_iff]

namespace Closed
variable {F v x} (h : Closed F v x)
include h

theorem advance (k : Leg → ℤ) :
    F (recut F v x k) = recut F v x (k + 1) := by
  rw [add_comm, recut_add, ←show pending (∅ : Finset Leg) = 1 by ext; simp [pending],
    ←vertex_eq_recut,h.vertex_start]
  simpa [show turn F v (pending ∅) = F ∘ v by ext; simp [turn,pending]] using
    map_recut F v x k F F (fun _ => rfl)

theorem iter (k : Leg → ℤ) (t : ℤ) :
    (F ^ t) (recut F v x k) = recut F v x (k + fun _ => t) := by
  induction t using int_ind with
  | zero => rw [zpow_zero]; exact congrArg (recut F v x) (add_zero k).symm
  | succ t =>
    rw [show k + (fun _ => t+1) = k+(fun _ => t)+1 by rw [add_assoc];rfl,
      ← h.advance, add_comm t, zpow_add,zpow_one,MulAut.mul_apply,F.injective.eq_iff]

theorem vertex_iter (k : Leg → ℤ) (s : Finset Leg) (t : ℤ) :
    (F ^ t) (vertex (turn F v k) (recut F v x k) s) =
      recut F v x (k + pending s + fun _ => t) := by
  rw [vertex_eq_recut F, ←recut_add,h.iter]

theorem recut (k : Leg → ℤ) : Closed F (turn F v k) (recut F v x k) := by
  rw [Closed,h.advance,recut_add]
  simp [Tori.recut]

end Closed

end OAI.NumberTheory.Langlands.LatticeModifications.Tori

/-! # Diagonal vectors, turns and reduction exponents -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

abbrev DVec (n : ℕ) (E G : Type) := E → Fin n → G

variable {n : ℕ} {E G H Leg : Type} [CommGroup G] [CommGroup H]

def powv (z : G) (c : Cochar n E) : DVec n E G := fun e i => z ^ c e i

lemma powv_add (z : G) (c d : Cochar n E) :
    powv z (c + d) = powv z c * powv z d := funext fun _ => funext fun _ => zpow_add _ _ _

@[simp] lemma powv_zero (z : G) : powv z (0 : Cochar n E) = 1 :=
  funext fun _ => funext fun _ => zpow_zero _

lemma powv_neg (z : G) (c : Cochar n E) : powv z (-c) = (powv z c)⁻¹ :=
  funext fun _ => funext fun _ => zpow_neg _ _

lemma powv_sum (z : G) (s : Finset Leg) (c : Leg → Cochar n E) :
    powv z (∑ a ∈ s, c a) = ∏ a ∈ s, powv z (c a) := by
  classical
  induction s using Finset.induction_on <;> simp_all [powv_add]

lemma powv_osum (z : G) (c : ℤ → Cochar n E) (m : ℤ) :
    powv z (osum c m) = oprod (fun t => powv z (c t)) m := by
  simp [osum, oprod, sub_eq_add_neg,div_eq_mul_inv, powv_sum,powv_add,powv_neg]


def vmap (f : G →* H) : DVec n E G →* DVec n E H where
  toFun x e i := f (x e i)
  map_one' := funext fun _ => funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => funext fun _ => map_mul _ _ _

lemma vmap_powv (f : G →* H) (z : G) (c : Cochar n E) : vmap f (powv z c) = powv (f z) c :=
  funext fun e => funext fun i => map_zpow f z (c e i)

variable (θ : Equiv.Perm E) (φ : MulAut G)

/-- Action of Frobenius. -/
def vfrob : MulAut (DVec n E G) where
  toFun x e i := φ (x (θ.symm e) i)
  invFun y e i := φ.symm (y (θ e) i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' _ _ := funext fun _ => funext fun _ => map_mul _ _ _

lemma vfrob_powv (z : G) (c : Cochar n E) :
    vfrob θ φ (powv z c) = powv (φ z) (shift θ c) := vmap_powv φ.toMonoidHom z (shift θ c)

lemma zpow_vfrob (t : ℤ) :
    (vfrob θ φ : MulAut (DVec n E G)) ^ t = vfrob (θ ^ t) (φ ^ t) := by
  induction t using int_ind with
  | zero => simp only [zpow_zero]; rfl
  | succ t =>
    rw [zpow_add,zpow_add,zpow_add,zpow_one,zpow_one,zpow_one]
    exact mul_left_inj _ (c := vfrob _ _)

variable (c : Leg → Cochar n E) (z : Leg → G)

/-- Diagonal factors of steps. -/
def factors : Leg → DVec n E G := fun i => powv (z i) (c i)

theorem turn_factors (k : Leg → ℤ) :
    turn (vfrob θ φ) (factors c z) k = factors (fold c θ k) (turn φ z k) := by
  funext i
  rw [turn,zpow_vfrob,factors,vfrob_powv]
  rfl

variable [Fintype Leg]

theorem closed_actual (β : G) (hc : ∑ i, c i = 0) :
    Closed (vfrob θ φ) (factors c (fun _ => β)) 1 := by
  simp [Closed,factors,←powv_sum,hc]

/-- Recut on reductions: this pins the sign convention in the arithmetic
motion law. -/
theorem recut_red (D : Cochar n E) (p : G) (hp : φ p = p) (k : Leg → ℤ) :
    recut (vfrob θ φ) (factors c (fun _ => p)) (powv p (-D)) k =
      powv p (-(D + disp c θ k)) := by
  have h (t : ℤ) : (φ ^ t) p = p := by
    induction t using int_ind <;> simp [zpow_add, MulAut.mul_apply,hp]
  rw [neg_add,powv_add,powv_neg,powv_neg]
  simp only [recut,div_eq_mul_inv,factors,zpow_vfrob,vfrob_powv,h,disp,powv_sum,powv_osum]

def GoodD (D : Cochar n E) : Prop := shift θ D = D + ∑ i, c i

theorem GoodD.zero (hc : ∑ i, c i = 0) : GoodD θ c 0 := by simp [GoodD,hc]

theorem GoodD.fold {θ c D} (h : GoodD θ (c : Leg → Cochar n E) D) (k : Leg → ℤ) :
    GoodD θ (fold c θ k) (D + disp c θ k) := by
  rw [GoodD,map_add,h,shift_disp,Finset.sum_sub_distrib]
  abel

theorem closed_red (p : G) (hp : φ p = p) (D) (h : GoodD θ c D) :
    Closed (vfrob θ φ) (factors c (fun _ => p)) (powv p (-D)) := by
  rw [Closed,vfrob_powv,hp,map_neg,h]
  simp only [factors, ←powv_sum,←powv_add, neg_add, add_assoc,neg_add_cancel,add_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
