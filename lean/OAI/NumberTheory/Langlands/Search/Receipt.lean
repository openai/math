module

public import OAI.NumberTheory.Langlands.Search.Compartment
public import OAI.NumberTheory.Langlands.LMS.ArithSetup
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
import OAI.NumberTheory.Langlands.EN.AugCost
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Target-side requirements for a compartment

Search instances in P1 and P7 share the mechanism giving a compartment
from a Gaussian lift compatible with optimizers. Their generic target
and arithmetic structures are different. Here we record a sufficient
target interface.

* `D` is the target arithmetic setup (P1 arithmetic LMS; P7 Gaussian stage).
* `E` is the neutral degree on the lattice representing the generic row.
* `f` is the score presentation of the generic row, with assumptions
  `Receipt D E f`. We are in the rank one case.
* `WindowReceipt` presents additionally the local row, with prism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search

open EN LMS

variable {S : Type} [CompleteLattice S] [Ranked S] [CutOK S]
variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {D : LMS.ArithSetup C V} {A : Row C}

structure Receipt (D : ArithSetup C V) (E : Degree S) (f : D.G A → Score2 S) : Prop where
  neutral : E.Neutral
  mass : den S = 1
  zero : f 0 = 0
  dist_eq (x y) : dist (f x) (f y) = dist x y
  surj : Function.Surjective f
  law (x) : (f x).law = displacement 0 x
  cone : D.G.Cone
  good : GoodHeight D.wt D.height (D.sunMap A)
  head (u x) : f x = .ind u → E u = -D.height x
  flag {s : RefSpec V} : s.Valid D.wt → ∀ z : D.Refs s A,
    ∃ e : FlagDegree S, ∀ x, e (f x) = -D.cost s z x


variable {E : Degree S} {f : D.G A → Score2 S}

structure WindowReceipt (D : ArithSetup C V) (f : D.G A → Score2 S)
    (v : V) {Y : Type} [Lattice Y] [Ranked Y] [BT Y] {o : Y}
    (P : Prism S o) (g : D.L v A → Y) : Prop where
  dist_eq (x y) : d₂ (g x) (g y) = dist x y
  send (x) : P.send (f x) = g (D.sun v x)
  J (x y) : P.J (f x) (g y) = (D.sunMap A (.loc v)).J x y

namespace Receipt

open Combinatorics.Langlands

variable (r : Receipt D E f)
include r

theorem norm (x) : dist (f x) 0 = dist x 0 := by
  rw [← r.zero, r.dist_eq]

theorem pair (x y) : (f x).pair (f y) = pairing x y := by
  rw [← Score2.pairing_eq]
  simp only [pairing, r.dist_eq, r.norm]

variable [FlagLayerTheorem.{0}]

theorem degree_eq {e : FlagDegree S} (he : ∀ x, e (f x) = -D.height x) :
    e.degree = E := by
  ext u
  obtain ⟨x, hx⟩ := r.surj (.ind u)
  rw [FlagLayerTheorem.degree_val, ← hx, he, r.head u x hx]

theorem lovasz (x) : E.lovasz (f x) = -D.height x := by
  obtain ⟨e, he⟩ := r.flag (RefSpec.valid_oneGen r.good.wt_nonneg) (fun _ => 0)
  simp only [ArithSetup.cost, augCost_zero] at he
  rw [← r.degree_eq he, FlagLayerTheorem.lovasz, he]

theorem minimizer {s : RefSpec V} (hs : s.Valid D.wt) (z : D.Refs s A)
    {e : FlagDegree S} (he : ∀ x, e (f x) = -D.cost s z x) :
    f (D.minimizer s z) = e.degree.hn2 := by
  obtain ⟨x, hx⟩ := r.surj e.degree.hn2
  have eq (y) :
      e (f y) - ↑(dist (f y) 0 ^ 2 / 2 : ℝ) = -obj (D.cost s z) y := by
    rw [he, r.norm, obj]
    exact (EReal.neg_add (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))).symm
  let := r.cone
  have h : IsHN (D.cost s z) (D.minimizer s z) := r.good.isHN_aug hs z
  rw [← hx]
  congr 1
  symm
  apply h.unique
  rw [← EReal.neg_le_neg_iff, ← eq, ← eq, hx]
  exact FlagLayerTheorem.optimal ..

end Receipt
end OAI.NumberTheory.Langlands.Search
