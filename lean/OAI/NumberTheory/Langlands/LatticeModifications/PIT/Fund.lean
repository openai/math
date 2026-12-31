module

public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Spectator
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-! Plate pricing via wires and grades. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply
open scoped Ac

namespace Lamp
variable {B : Bench} (p : Lamp B)

abbrev attach (f : p.eye.Fitted) : Socket B :=
  ⟨p.H, p.eye, f⟩

theorem wr_rcyl (f : p.eye.Fitted) (h : p.eye.Rich) {X}
    (S : p.Cut X) (Z : B.N) :
    p.wr S Z = (p.attach f).rcyl Z S := by
  have r : ∃ u : B.Arr X X, (p.eye.map u).range = S := by
    obtain ⟨g,r⟩ := h.columns S S.incl
    obtain ⟨u,e⟩ := h.onto (g ≫ₐ S.incl)
    exact ⟨u, by rw [e,r]; simp⟩
  unfold wr
  rw [dite_eq_left r, p.eye.map_wr]
  conv_rhs => rw [← r.choose_spec]
  exact ((p.attach f).rcyl_range ..).symm
end Lamp

namespace Plate
variable {I : Type} {M : Machine I} {p : Lamps M}
variable (P : Plate p) (i : I)

open Classical in
def fund (g : Grade) (r : Slip M i) : (p i).Cut ((M.R i).v g) :=
  if h : deg (undeg g) = g then h ▸ P.signed i (undeg g) r else ⊥

set_option backward.isDefEq.respectTransparency.types false in
theorem fund_deg (A : Tokens) (r : Slip M i) :
    P.fund i (deg A) r = P.signed i A r := by
  unfold fund
  rw [undeg_deg]
  simp


variable (f : (p i).eye.Fitted) (h : (p i).eye.Rich)
include h

theorem atom_eq_lcyl (X : M.N i) (g : Grade) (r : Slip M i) :
    P.atom i ⟨g,X⟩ r =
      ((p i).attach f).lcyl X (P.fund i g r) := by
  by_cases e : deg (undeg g) = g
  · obtain ⟨A,rfl⟩ : ∃ A, g = deg A := ⟨_,e.symm⟩
    erw [fund_deg, Socket.lcyl_eq]
    unfold atom
    rw [Lamp.wr_rcyl _ f h]
    unfold Machine.orient word
    dsimp only
    rw [dite_eq_left (congrArg deg (undeg_deg A))]
    suffices aux : ∀ (B : Tokens) (e : B = A),
        ((p i).eval.map
          ((tBraid (M.V i B) X).hom ≫ₐ
            X ◁ₐ ((congrArg (M.V i) e).rec (aid _) :
              Mor (M.V i B) (M.V i A)))).push
          (((p i).attach f).rcyl X (P.signed i B r)) =
        ((p i).eval.map (tBraid (M.V i A) X).hom).push
          (((p i).attach f).rcyl X (P.signed i A r)) from aux _ (undeg_deg A)
    rintro _ rfl
    simp
  · have em : M.orient i ⟨g,X⟩ = 0 := by simp [Machine.orient, word, e]; exact Mor.seq_zero ..
    simp [atom, em, fund, e]
    exact (Socket.lcyl_bot ((p i).attach f) (X := (M.R i).v g) X).symm

theorem atom_deg (X : M.N i) (A : Tokens) (r : Slip M i) :
    P.atom i ⟨deg A,X⟩ r =
      ((p i).attach f).lcyl X (P.signed i A r) :=
  (P.atom_eq_lcyl i f h X (deg A) r).trans (congrArg _ (P.fund_deg i A r))

end Plate
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
