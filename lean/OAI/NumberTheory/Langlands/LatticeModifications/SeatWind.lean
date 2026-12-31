module

public import OAI.NumberTheory.Langlands.LatticeModifications.Passport
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
public import OAI.NumberTheory.Langlands.LatticeModifications.SextantScale

/-!
# Seat passport acts on residue
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace uAtlas
open _root_.OAI.NumberTheory.Langlands.Witt isoJet
variable [Finite E] {σ : E ≃ E} {m : ℕ∞} (h : Room w 1 m)


variable {x y : (uAtlas p k σ w 1) A} {r : (((action p k σ h).gd)).arr A}

include h in
omit [Finite E] in
lemma Room.pos_one : 0 < m :=
  lt_of_lt_of_le (lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1)
    ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))) h

variable {t : (uAtlas p k σ w 1) ⟶ lat p k n} {i : E}

omit [Finite E] in
lemma seat_down (s : VertexSeat t i (lat.universal p k n)) :
    VertexSeat t i (((lat.universal p k n)).shrink 1) := by
  obtain ⟨j,d,e⟩ := s
  exact ⟨j,1+d,fun y => show shrinkBy 1 (((lat.universal p k n)).atPt (t.app y)) = _ by rw [e,shrinkBy_add]⟩

abbrev seatWind (s : VertexSeat t i (lat.universal p k n)) : EQC ((action p k σ h).gd) :=
  (vertexPassport h h.pos_one s (seat_down s) (d := 1) (by simp) (by simp)).descend
    ((lat.universal p k n)).down_shrink.le

variable [PerfectRing A p] {g : Gauge n E (Ghost p A)}

lemma seatLift (s : VertexSeat t i (lat.universal p k n)) (e : ((action p k σ h).gd).Edge r x y)
    (j : Imprint ((passportDry p k σ h).app r) g) (v) :
    ∃ u, (seatWind h s).act e (lat.residue (lat.pt_lattice (t.app x)) v) =
      lat.residue (lat.pt_lattice (t.app y)) u ∧ u.val = MatUnit.aut (g i) v.val := by
  exact ⟨_, (vertexPassport h h.pos_one s (seat_down s) (d := 1) (by simp)
    (by simp)).act_proj _ e ⟨_,j,rfl⟩ v, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
