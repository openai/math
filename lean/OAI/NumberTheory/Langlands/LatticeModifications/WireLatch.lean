module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wire
public import OAI.NumberTheory.Langlands.LatticeModifications.KilnLatch
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cost

/-!
# Slack comparison
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) {X Y Z : N}

lemma slack_le (d : Mor X Y) (p : Mor X Z) (B : G.Cut Z) (A : G.Cut X) :
    G.slack d p B ≤ G.shortfall A + (G.cost A p B / G.W + G.cost A d ⊥ / G.W) := by
  rw [slack, G.shortfall_gap, G.shortfall_gap, ← add_div, ← add_div,
    G.cost_gap_comap, G.cost_gap_comap]
  apply div_le_div_of_nonneg_right _ G.pos.le
  exact (gap_triangle ..).trans (add_le_add le_rfl (G.gap_right_inf ..))

lemma cost_zero_of_le {A} (f : Mor X Y) {B} (h : A ≤ G.comap f B) :
    G.cost A f B = 0 := by
  rw [G.cost_gap_comap, G.gap_def, inf_eq_left.mpr h, sub_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
open scoped Ac

variable {s : Stove} {M : s.Press} {X Y : s.Wire}
variable {e : s.ι → ℝ}
variable {f : Mor X.v Y.v} {g : Mor X.a Y.a} {h : ∀ k, Mor (X.b k) (Y.b k)}
variable {Z : s.Wire}
variable {p : Mor X.v Z.v} {q : Mor X.a Z.a} {r : ∀ k, Mor (X.b k) (Z.b k)}

lemma Tracks.slack (sd : X.Tracks Y f g h) (sp : X.Tracks Z p q r)
    (hx : X.Full) (out : Y.Shows M e) {S T} (tip : Z.Runs M S T) :
    Under s.V e (fun k => (s.c k).slack (h k) (r k) (T k)) (fun _ => s.G.slack g q S) := by
  let A := s.G.latch g q S
  have sal : s.D.sal A := s.D.inf (s.D.comap _ tip.1) (s.D.comap _ (s.D.bot _))
  obtain ⟨B,v⟩ := runs (X := X) M sal
  apply ((v.shortfall hx).add ((sp.price hx v tip.shows).add (sd.price hx v out.cut))).via
  apply Filter.Eventually.of_forall
  intro k
  rw [s.G.cost_zero_of_le q (show A ≤ s.G.comap q S from inf_le_left),
    s.G.cost_zero_of_le g (show A ≤ s.G.comap g ⊥ from inf_le_right), zero_div,
    add_zero, add_zero, zero_add, zero_add]
  exact sub_le_sub (sub_le_sub ((s.c k).slack_le ..) (le_refl (s.G.slack g q S))) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
