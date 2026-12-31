module

public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.Ramp.RampUncross
import Mathlib.Topology.Semicontinuity.Basic
import OAI.Geometry.Langlands.ClosedMidpointInduction
import OAI.NumberTheory.Langlands.AptMetric
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Uncrossing implies concavity

Geodesic concavity follows from a shifted supermodular inequality
and upper semicontinuity. We argue in a two-point apartment,
using only lattice operations and shifts to approach the midpoint
while not decreasing the sum of the two function values.
-/

@[expose] public section

open Filter Topology
namespace OAI.NumberTheory.Langlands

open Geometry.Langlands Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {f : X → EReal}

/-- Shifted supermodular inequality. Uncrossing with an offset pays. -/
def Uncross (f : X → EReal) : Prop :=
  ∀ x y, ∀ t ≥ 0, f x + f y ≤ f (x ⊓ shift y t) + f (y ⊔ shift x (-t))

theorem uncross_at {x y : X} {t c : ℝ}
    (h : f x + f (shift y t) ≤ f (x ⊔ shift y t) + f (x ⊓ shift y t))
    (h₁ : f (shift y t) = f y + c)
    (h₂ : f (shift (y ⊔ shift x (-t)) t) = f (y ⊔ shift x (-t)) + c) :
    f x + f y ≤ f (x ⊓ shift y t) + f (y ⊔ shift x (-t)) := by
  rw [← (EReal.addLECancellable_coe c).add_le_add_iff_right, add_assoc, ← h₁,
    add_assoc, ← h₂, shift_sup, shift_shift, neg_add_cancel, shift_zero,
    sup_comm, add_comm (f (_ ⊓ _))]
  exact h

theorem Supermodular.uncross (h : Supermodular f)
    {c : ℝ} (hs : ∀ x t, f (shift x t) = f x + ↑(t * c)) :
    Uncross f :=
  fun _ _ _ _ => uncross_at (h ..) (hs ..) (hs ..)

open Langlands.BT

variable [MetricSpace X] [BTMetric X] [Flat X]

theorem Uncross.midpoint (h : Uncross f) (hu : UpperSemicontinuous f)
    {x y : X} {a b : ℝ} (hx : ↑a ≤ f x) (hy : ↑b ≤ f y) :
    ↑((a + b) / 2) ≤ f (interp x y (1/2)) := by
  rw [interp_eq_apt]
  let P (u v : Ramp) := (a : EReal) + b ≤ f (apt x y u) + f (apt x y v)
  have step : ∀ u v, P u v → ∀ t ≥ 0, P (u ⊓ v.add t) (v ⊔ u.add (-t)) := by
    intro u v huv t ht
    unfold P
    rw [apt_inf, apt_sup, apt_add, apt_add]
    exact huv.trans (h _ _ _ ht)
  have symm : ∀ u v, P u v → P v u := fun _ _ huv => huv.trans_eq (add_comm ..)
  have init : P 0 .id := by simpa [P] using add_le_add hx hy
  obtain ⟨u,v,hp,h₁,h₂⟩ := Ramp.tendsto_midpoint_of_uncross P step symm init
  by_contra! he
  obtain ⟨n,hx',hy'⟩ := (Eventually.and
    ((tendsto_apt x y h₁).eventually (hu _ _ he))
    ((tendsto_apt x y h₂).eventually (hu _ _ he))).exists
  exact ((hp n).trans_lt (EReal.add_lt_add hx' hy')).ne
    (by rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring)

theorem Uncross.eGeoConcave (h : Uncross f) (hu : UpperSemicontinuous f) :
    EGeoConcave f := by
  have := cat X
  intro x a hx y b hy t ht ht'
  refine of_closed_midpoint (P := fun u => ↑((1-u)*a+u*b) ≤ f (interp x y u))
    (by simpa) (by simpa) ?_ ?_ ht ht'
  · intro s hs t ht _ es et
    have hm := h.midpoint hu es et
    rw [interp_interp x y hs.1 hs.2 ht.1 ht.2 (by norm_num) (by norm_num)] at hm
    convert hm using 2
    · ring
    · ring_nf
  · refine isClosed_Icc.inter ?_
    have h₁ : Continuous (interp x y) := continuous_const.interp continuous_const continuous_id
    have h₂ : Continuous (fun u : ℝ => (↑((1-u)*a+u*b) : EReal))
      := continuous_coe_real_ereal.comp (by fun_prop)
    exact hu.IsClosed_hypograph.preimage (h₁.prodMk h₂)

theorem Supermodular.eGeoConcave (h : Supermodular f) (hu : UpperSemicontinuous f)
    {c : ℝ} (hs : ∀ x t, f (shift x t) = f x + ↑(t * c)) :
    EGeoConcave f :=
  (h.uncross hs).eGeoConcave hu

end OAI.NumberTheory.Langlands
