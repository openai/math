module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-! # Upper bound in the limit -/

@[expose] public section

namespace OAI.Topology.Langlands

open Filter _root_.Topology

variable {I : Type*} {f : Filter I} {a b : ℝ} {x y : I → ℝ}

def Ceiling (x : I → ℝ) (f : Filter I) (a : ℝ) :=
  ∀ b, a < b → ∀ᶠ i in f, x i < b

lemma ceiling_of_tendsto (h : Tendsto x f (𝓝 a)) : Ceiling x f a :=
  (tendsto_order.mp h).2

namespace Ceiling

lemma const (a) : Ceiling (fun _ => a) f a := ceiling_of_tendsto tendsto_const_nhds

lemma mono (h : Ceiling x f a) (g : y ≤ᶠ[f] x) : Ceiling y f a :=
  fun b hb => (g.and (h b hb)).mono fun _ e => e.1.trans_lt e.2

lemma add (h : Ceiling x f a) (g : Ceiling y f b) :
    Ceiling (fun i => x i + y i) f (a+b) := by
  intro r hr
  filter_upwards [h ((r+a-b)/2) (by linarith), g ((r-a+b)/2) (by linarith)]
  intro i hi gi
  linarith

lemma sub (h : Ceiling x f a) (g : Tendsto y f (𝓝 b)) :
    Ceiling (fun i => x i - y i) f (a-b) := by
  simp only [sub_eq_add_neg]
  exact h.add (ceiling_of_tendsto g.neg)

lemma le [f.NeBot] (h : Ceiling x f a) (g : Tendsto y f (𝓝 b)) (e : y ≤ᶠ[f] x) :
    b ≤ a := le_of_forall_gt_imp_ge_of_dense fun r hr =>
  le_of_tendsto g ((h.mono e r hr).mono fun _ => le_of_lt)

lemma tendsto (h : Ceiling x f a) (g : Ceiling (fun i => -x i) f (-a)) :
    Tendsto x f (𝓝 a) :=
  tendsto_order.mpr ⟨fun _ e => (g _ (neg_lt_neg e)).mono fun _ => neg_lt_neg_iff.mp,h⟩

lemma sum {J : Type*} {t : J → I → ℝ} {r : J → ℝ}
    (s : Finset J) (h : ∀ j, Ceiling (t j) f (r j)) :
    Ceiling (fun i => ∑ j ∈ s, t j i) f (∑ j ∈ s, r j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (f := f) 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

end Ceiling
end OAI.Topology.Langlands
