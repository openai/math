module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailCross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail.RailGrid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.OverlapHereditary

/-! # Vanishing corners -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}

/-- Vanishing of the dual overlap at the base. -/
lemma base_eq (s t : Spin X) (h : r.Covers s.inv t.inv) :
    (r.base X ⊓ r.turn s (r.base X)) ⊔ (r.base X ⊓ r.turn t (r.base X)) = r.base X := by
  obtain ⟨U,V,j,hs,ht⟩ := h
  have hu : U ≤ (r.turn s (r.base _)).val :=
    (Form.le_reframe_iff ..).mpr hs
  have hv : V ≤ (r.turn t (r.base _)).val :=
    (Form.le_reframe_iff ..).mpr ht
  let x : r.Page X := ⟨U, Form.edist_lt_of_le (j.1 (by simp))⟩
  let y : r.Page X := ⟨V, Form.edist_lt_of_le (j.1 (by simp))⟩
  have hx : x ≤ r.base X ⊓ r.turn s (r.base X) := le_inf (j.1 (by simp [x])) hu
  have hy : y ≤ r.base X ⊓ r.turn t (r.base X) := le_inf (j.1 (by simp [y])) hv
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  rw [← Form.Component.val_le_val]
  apply j.2
  rintro _ (rfl|rfl)
  · exact Form.Component.val_le_val.mpr (hx.trans le_sup_left)
  · exact Form.Component.val_le_val.mpr (hy.trans le_sup_right)

variable [W.Laws]

lemma corner_le (a : Dyad X) (n)
    (h : r.Covers (a.s n).hom (a.t n).hom) :
    (r.grid a).D n ≤ (r.grid a).B n ⊔ (r.grid a).C n := by
  have j := r.base_eq (a.s n).rev (a.t n).rev h
  have p := r.turn_mono (a.u n) (j.symm.le.trans (sup_le_sup inf_le_right inf_le_right))
  rw [r.turn_sup] at p
  have e₁ : r.turn (a.u n) (r.turn (a.s n).rev (r.base X)) = (r.grid a).B n := by
    rw [Dyad.u, turn_trans, turn_rev]
    rfl
  have e₂ : r.turn (a.u n) (r.turn (a.t n).rev (r.base X)) = (r.grid a).C n := by
    rw [a.u', turn_trans, turn_rev]
    rfl
  rwa [grid_D, ← e₁, ← e₂]

lemma sharp (a : Dyad X)
    (hf : ∀ n, r.Covers (a.s n).hom (a.t n).hom)
    (hr : ∀ n, r.Covers (a.s n).inv (a.t n).inv) :
    a.Sharp := by
  rw [← r.grid_sharp]
  apply Meter.Grid.sharp_of_diamond
  · exact fun n => (r.corner_le a n (hf n)).trans (sup_le_sup le_sup_right le_rfl)
  · intro n
    rw [sup_comm]
    exact r.base_eq (a.s n) (a.t n) (hr n)

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
