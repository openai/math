module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Panels
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack.StackCore
import OAI.NumberTheory.Langlands.BandMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Splitting interface

Interface for the binary-tree induction. `J U` denotes the rectangle up
to depth `h`, for the stack `U` at per-label order `w`; `z U c` is the bend
at the contact level `c` (its gauge runs to the top corresponding to
`c` times the total order). The conclusions for a split are:

* `loss`: the intersection area bound
* `span`: the sharp bound at depth, and the spanning identity up to
  any affordable raise of the bend
* `pay`: the comparison of bends upon passing to a sub-stack and going
  deeper in contact

All areas are raw (no degree denominators).

Also a few general stack facts used in the proof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split

open Packet Chamber Real

variable {G X : Type}

/-- The contacts within `U` are ≥ c. -/
def Bound (P : PhaseData G) (U : Stack G) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ g ∈ U.labels, ∀ h ∈ U.labels, g ≠ h → c ≤ P.contact g h

structure Law [Lattice X] [Ranked X] [BT X] (P : PhaseData G) (B w h : ℝ)
    (o : X) (J : Stack G → X) (z : Stack G → ℝ → X) : Prop where
  floor (U) : o ≤ J U
  size {U : Stack G} : U.Valid P P.L → U.total w ≤ B →
    area o (J U) = h * (U.total w * (U.r - U.l))
  mono {U V : Stack G} : U.Valid P P.L → U.total w ≤ B → U.Sub V → J V ≤ J U
  loss {U V W : Stack G} {c} : U.Valid P P.L → U.total w ≤ B → U.Split P c V W →
    area o (J V ⊓ J W) ≤ V.total w * W.total w * c * (exp U.r - exp U.l)
  span {U V W : Stack G} {c t} : U.Valid P P.L → U.total w ≤ B → U.Split P c V W →
    Bound P U c → 0 ≤ t → t + U.total w * c * exp U.r ≤ h →
    let y := shift (z U c) t
    J U ⊓ y = (J V ⊓ y) ⊔ (J W ⊓ y) ∧ J V ⊓ J W ≤ y ∧
      area o (J V ⊓ J W) = V.total w * W.total w * c * (exp U.r - exp U.l)
  pay {U V : Stack G} {c d} : U.Valid P P.L → U.total w ≤ B →
    U.Sub V → V.labels.Nonempty → Bound P U c → c ≤ d →
    z U c ≤ shift (z V d) ((U.total w - V.total w) * c * exp U.r)

variable {P : PhaseData G} {U : Stack G} {w : ℝ}

lemma total_mass (h : U.Valid P P.L) (hw : 0 ≤ w) :
    (U.band.profile w).mass = U.total w * (U.r - U.l) := by
  rw [Band.mass_profile, max_eq_left hw, h.mass, ← mul_assoc]
  rfl

open MeasureTheory in
lemma total_cost (h : U.Valid P P.L) (hw : 0 ≤ w) :
    (U.band.profile w).cost = U.total w * (exp U.r - exp U.l) := by
  rw [Band.cost_profile, max_eq_left hw, Stack.total, mul_assoc]
  congr 1
  rw [Band.cost_fiber, tsum_eq_sum (s := U.labels)]
  · rw [Stack.card, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl ?_
    intro g hg
    rw [show U.band.fiber g = Set.Ico U.l U.r by ext; simp [hg],
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.lt.le, integral_exp]
  · intro g hg
    simp [Band.fiber, hg]

lemma total_veil (h : U.Valid P P.L) (hw : 0 ≤ w) :
    P.Veil U.l (U.total w) (U.band.profile w) := by
  obtain ⟨k, hk⟩ := h.labels
  have hs : U.r ≤ U.l + P.L := by linarith only [h.short]
  refine ⟨U.total_nonneg hw, (U.support w).trans (fun _ e => ⟨e.1, e.2.trans_le hs⟩), ?_⟩
  intro s r
  rw [h.raw hw hk]
  split <;> simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split
