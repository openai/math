module

public import OAI.NumberTheory.Langlands.Profile.Edge
import Mathlib.Topology.Order.OrderClosed

/-!
# Refinement with errors; double transitive refinement
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Profile

open Filter Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

namespace Splits

variable {D E : Profile G → Prop} {a b c d : Profile G}

theorem nonpos (s : Splits D) (ha : D a) (hb : D b) (ab : a ≤ b)
    (X : Profile G → Profile G → ℝ) (r : Profile G → ℝ)
    (base : X a a ≤ 0)
    (step : ∀ a b c, D a → D b → D c → a ≤ b → b ≤ c → X a c ≤ X a b + X b c)
    (small : ∀ z ∈ tsupport (b-a), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in edge D z, X i.1 i.2 ≤ (r i.1 - r i.2) * ε) :
    X a b ≤ 0 := by
  have k (ε : ℝ) (he : 0 < ε) : X a b ≤ (r a - r b) * ε :=
    s.induction_edge_on ha hb ab (fun a b => X a b ≤ (r a - r b) * ε)
      (by simpa)
      (fun a b c p q r l m i j => (step a b c p q r l m).trans
        ((add_le_add i j).trans_eq (by rw [← add_mul,sub_add_sub_cancel])))
      (fun z hz => small z hz ε he)
  rw [← mul_zero (r a - r b)]
  exact ge_of_tendsto
    ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id).const_mul _)
    (eventually_mem_nhdsWithin.mono k)

theorem double (s : Splits D) (t : Splits E) (ha : D a) (hb : D b) (ab : a ≤ b)
    (hc : E c) (hd : E d) (cd : c ≤ d)
    (P : Profile G → Profile G → Profile G → Profile G → Prop)
    (base : P a a c d)
    (base' : ∀ a b, P a b c c)
    (vert : ∀ a b e, D a → D b → D e → a ≤ b → b ≤ e →
      P a b c d → P b e c d → P a e c d)
    (horiz : ∀ a b c d e, D a → D b → E c → E d → E e → a ≤ b → c ≤ d → d ≤ e →
      P a b c d → P a b d e → P a b c e)
    (small : ∀ z ∈ tsupport (b-a), ∀ z' ∈ tsupport (d-c),
      ∀ᶠ j in edge E z', ∀ᶠ i in edge D z, P i.1 i.2 j.1 j.2) :
    P a b c d := by
  refine s.induction_edge_on ha hb ab (P · · c d) base vert fun z hz =>
    t.induction_edge_on hc hd cd (fun c d => ∀ᶠ i in edge D z, P i.1 i.2 c d)
      (Eventually.of_forall fun _ => base' _ _) ?_ (small z hz)
  intro c d e u v w l m p q
  filter_upwards [edge_valid D z,p,q] with _ h i j
  exact horiz _ _ c d e h.1 h.2.1 u v w h.2.2 l m i j

end Splits
end OAI.NumberTheory.Langlands.Profile
