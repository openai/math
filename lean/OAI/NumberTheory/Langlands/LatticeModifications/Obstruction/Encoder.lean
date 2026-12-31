module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.CubeTrace.Trace

/-!
# Encoder: value of the lifted objective on a product lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

/-- Rates for slots moving according to a dial pattern. -/
def Book.rates {M : Ac.{0}} {J L I : Type} [Fintype J] (B : Book M J L)
    (q : Params) (s : I → Dial L) (x : J → ℝ) (i : I) : M → ℝ :=
  B.rate q (s i) x

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {J L I : Type} [Fintype J] [Fintype I]

structure Encoder (B : Book M J L) (q : Params) (X : Block W f I) where
  lab : Regime W f B q
  small : Fintype.card I ≤ q.R ^ 2
  offset : Sb X.out → ℝ
  cap : ℝ
  admissible : Regular offset cap
  dial : I → Dial L
  good : ∀ {x}, InCube x → X.Fair (B.rates q dial x) q.R

abbrev Block.Cuts (X : Block W f I) := ∀ i, Sb (X.lift i).obj
abbrev Block.Fiber (X : Block W f I) := Sb X.out × X.Cuts


namespace Encoder

variable {B : Book M J L} {q : Params} {X : Block W f I} (e : Encoder B q X)
open Finset CubeTrace

abbrev charge := B.rates q e.dial

def objective (x : J → ℝ) (u) := e.offset u + X.fees (e.charge x) q.R u

def pay (x : J → ℝ) (v : X.Cuts) := ∑ i, e.charge x i (v i).obj

def loss (_e : Encoder B q X) (u : Sb X.out) (v : X.Cuts) :=
  q.R * ∑ i, rdist u (X.project (X.lift i) (v i))

def net (x : J → ℝ) (p : X.Fiber) :=
  e.offset p.1 + (e.pay x p.2 - e.loss p.1 p.2)

def grad (j : J) (p : X.Fiber) := ∑ i, B.grad q (e.dial i) j (p.2 i).obj

variable {x : J → ℝ}

lemma regular (hx : InCube x) :
    Regular (e.objective x) (e.cap + Fintype.card I * q.R) :=
  e.admissible.add (e.good hx).regular

lemma net_sum (x p) :
    e.net x p = e.offset p.1 +
      ∑ i, offer (X.project (X.lift i)) (fun V => e.charge x i V.obj) q.R p.1 (p.2 i) := by
  rw [net,pay,loss,mul_sum, ← sum_sub_distrib]
  rfl

lemma le_objective (hx : InCube x) (p) :
    e.net x p ≤ e.objective x p.1 := by
  rw [net_sum,objective]
  apply add_le_add_right
  exact sum_le_sum fun i _ => ((e.good hx).paid i).sound.offer_le _ _

lemma objective_le {u : Sb X.out} {b : ℝ} (h : ∀ v, e.net x (u,v) ≤ b) :
    e.objective x u ≤ b := by
  rw [objective, ← le_sub_iff_add_le']
  apply sum_ciSup_le
  intro v
  have k := h v
  rwa [net_sum, ← le_sub_iff_add_le'] at k

lemma net_bound (hx : InCube x) : BddAbove (Set.range (e.net x)) := by
  refine ⟨(e.cap + Fintype.card I * q.R) * rk (⊤ : Sb X.out), ?_⟩
  rintro _ ⟨p,rfl⟩
  exact (e.le_objective hx p).trans ((le_abs_self _).trans
    (((e.regular hx).abs_le p.1).trans
      (mul_le_mul_of_nonneg_left (rk_mono le_top) (e.regular hx).nonneg)))

lemma net_super (hx : InCube x) (u v) :
    e.net x u + e.net x v ≤ e.net x (u ⊓ v) + e.net x (u ⊔ v) := by
  rw [add_comm (e.net x (u ⊓ v))]
  simp only [net_sum]
  apply (add_add_add_comm ..).le.trans
  refine le_trans ?_ (add_add_add_comm ..).le
  apply add_le_add (e.admissible.supermod u.1 v.1)
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun i _ => ((e.good hx).paid i).sound.offer_super ..

lemma shift [DecidableEq J] (x j h u) :
    e.net (hop x j h) u = e.net x u + h * e.grad j u := by
  simp only [net,pay,grad,charge,Book.rates,Book.rate_hop,sum_add_distrib,← mul_sum]
  ring

lemma grad_mod (j u v) :
    e.grad j (u ⊓ v) + e.grad j (u ⊔ v) = e.grad j u + e.grad j v := by
  rw [add_comm]
  simp only [grad, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => (e.lab.grad (e.dial i) j).add.modular ..


def mass (_e : Encoder B q X) (v : X.Cuts) := ∑ i, rk (X.project (X.lift i) (v i))

lemma mass_nonneg (v) : 0 ≤ e.mass v := sum_nonneg fun _ _ => rk_nonneg _

lemma mass_le (v) : e.mass v ≤ q.R ^ 2 * rk (⊤ : Sb X.out) := calc
  _ ≤ ∑ _i : I, rk (⊤ : Sb X.out) := sum_le_sum fun _ _ => rk_mono le_top
  _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right e.small (rk_nonneg (⊤ : Sb X.out))

lemma mass_mod (u v) :
    e.mass (u ⊓ v) + e.mass (u ⊔ v) = e.mass u + e.mass v := by
  rw [add_comm]
  simp only [mass, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sup_apply,Pi.inf_apply,X.project_sup _ e.lab.toStudio,
    X.project_inf _ e.lab.toStudio,rk_sup_add_rk_inf]

include e in
lemma project_mono (i) : Monotone (X.project (X.lift i)) := by
  intro u v h
  rw [← inf_eq_left, ← X.project_inf _ e.lab.toStudio, inf_eq_left.mpr h]

lemma mass_mono : Monotone e.mass :=
  fun _ _ h => sum_le_sum fun i _ => rk_mono (e.project_mono i (h i))


lemma loss_lip (a) {u v} (h : u ≤ v) :
    |e.loss a v - e.loss a u| ≤ q.R * (e.mass v - e.mass u) := by
  have hR := e.lab.valid.R_pos.le
  rw [loss,loss, ← mul_sub, abs_mul, abs_of_nonneg hR]
  apply mul_le_mul_of_nonneg_left _ hR
  rw [mass,mass, ← sum_sub_distrib, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [← rdist_of_le (e.project_mono i (h i)), abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (rdist_triangle ..), by
    rw [rdist_comm (X.project ..)]
    exact sub_le_iff_le_add'.mpr (rdist_triangle ..)⟩

end Encoder

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
