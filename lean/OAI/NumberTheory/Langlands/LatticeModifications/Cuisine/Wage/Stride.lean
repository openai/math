module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Seats
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Booking
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Honors

/-!
# Paying after the spot match
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

open Cube PIT Supply Sleeve

variable {I : Type} {M : Machine I} {n : ℕ}
variable [Serre.Available.{0}] {p : Lamps M}
variable {Z : Type}

variable [GeneralizedBooleanAlgebra Z]
variable {s : Station I} [s.U.CI] {w : Wage s.U p Z} {post : Post M} {q : Spot w.recipe}
variable {x u : Qty} {b g : ℚ}

section
variable {U : UFrame I} {w : Wage U p Z}

omit [GeneralizedBooleanAlgebra Z] in
lemma Stride.spins (h : w.Stride u g) (pose : w.pose x b) :
    w.Spins (n := n) u g (rates x u) (rates b g) :=
  ⟨fun _ => h.repeat_pose pose _, fun _ _ => rates_edge _ _, fun _ _ => rates_edge _ _⟩

end

omit [s.U.CI] in
lemma Offer.matches_of_charges {fee} (o : w.Offer post q fee)
    (c : w.Charges s fee) (r : post.Real s) : w.Matches post q := by
  intro _ _ _ _ _ _ pose slot z
  by_contra ne
  exact (rk_strictMono (lt_of_le_of_ne (o.covers pose slot z) (Ne.symm ne))).ne
    ((c pose (r slot) z).trans (o.price pose slot z).symm)

section
variable {U : UFrame I} [U.CI] {w : Wage U p Z}
variable {x : Vtx n → Qty} {b : Vtx n → ℚ} {B : Box M n}

lemma honors_iff_settles (full : ∀ v, w.Full (x v) (B.obj v))
    (edges : ∀ v t e, w.Paid (x v) (b v) (x t) (b t) (B.edge v t e)) :
    w.Honors B x b ↔ ∀ z, w.Settles B x z (fun v => w.share z (x v) (b v) (B.obj v)) := by
  have eq (z) : NoGap (fun v => w.earns z (x v) (b v) (B.obj v))
      (fun v t e => w.map z (x v) (b v) (x t) (b t) (B.edge v t e)) ↔ _ :=
    noGap_iff_range _ (fun _ => w.insert_monic ..)
      (fun v t e => ((edges v t e).accord (full v) (full t)).insert z)
      (fun v => (full v).insert_range z _)
  exact ⟨fun h z => (eq z).mp (h.clears z), fun h => ⟨edges,fun z => (eq z).mpr (h z)⟩⟩

end

lemma SprintsOn.honors {x : Vtx n → Qty} {b : Vtx n → ℚ}
    {Y : Fin n → I → Tokens} {P : Battery M} {f : ∀ j, StepOp (Y j) P} {A m E c}
    (h : w.SprintsOn q f A m x E c b) (seats : Seats s w)
    (grid : Grid s.U post f A m x E c)
    (pose : ∀ v, w.pose (x v) (b v)) (real : post.Real s)
    (mat : w.Matches post q) :
    w.Honors (strideBox f A E) x b := by
  refine (honors_iff_settles (B := strideBox f A E) (fun v => seats.full (pose v) (real (grid.slot v))) h.edges).mpr ?_
  intro z
  have eq := funext fun v => mat (pose v) (grid.slot v) z
  exact eq ▸ h.settles z

lemma SprintTerms.supply {U : UFrame I} {w : Wage U p Z} {q : Spot w.recipe}
    {t d} {r : Route M} (h : w.SprintTerms post q t r d) :
    w.SprintSupply post q t r.pitch d :=
  fun u g p => ⟨_, (h u g p).choose_spec.1⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage
