module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Room
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.RefineryBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripTensor

/-!
# Clipping to shift both labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Scope.Valid

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]
  {R : Scope L W} [RoomAPI]
  (h : R.Valid) {a b c : ℝ} {x : L} (hx : R.Good x)
include h hx

theorem lower_strip (hab : a ≤ b) :
    shift 0 a ≤ R.pt (R.strip a b x) := by
  have s := h.sees_strip hab hx
  have u := h.sees_inf s (h.sees_base b)
  rw [← (h.pt_eq_iff (h.sees_sup (h.sees_base a) u) s).mpr (h.strip_clip le_rfl hab le_rfl hx),
      h.fm.pt_sup (h.sees_base _) u, h.fm.pt_base]
  exact le_sup_left

theorem truncate_strip (hac : a ≤ c) (hcb : c ≤ b) :
    R.pt (R.strip a b x) ⊓ shift 0 c = R.pt (R.strip a c x) := by
  have s := h.sees_strip (hac.trans hcb) hx
  have u := h.sees_inf s (h.sees_base c)
  have e := (h.pt_eq_iff (h.sees_sup (h.sees_base a) u) (h.sees_strip hac hx)).mpr
    (h.strip_clip le_rfl hac hcb hx)
  rw [← e, h.fm.pt_sup (h.sees_base _) u, h.fm.pt_inf s (h.sees_base _),
    h.fm.pt_base, h.fm.pt_base]
  exact (sup_of_le_right (le_inf (h.lower_strip hx (hac.trans hcb)) (shift_mono_right _ hac))).symm

theorem clip_neg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    R.pt (R.strip (-(t+u)) 0 x) ⊓ shift 0 (-u) =
      shift (R.pt (R.strip (-t) 0 x)) (-u) := by
  have l : -(t+u) ≤ -u := by linarith
  rw [h.truncate_strip hx l (by linarith)]
  have s := h.sees_strip l hx
  have e := (h.pt_eq_iff (h.sees_slide s hu)
    (h.sees_strip (add_le_add_left l u) hx)).mpr (h.slide_strip l hx hu)
  rw [h.fm.pt_slide s hu, neg_add_cancel, show -(t+u)+u = -t by ring] at e
  rw [← e]
  simp

end Section.Scope.Valid

end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
  [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v) [s.Good]


theorem sun_clip_sup (p) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    M.sun s p (t+u) ⊔ shift 0 u = shift (M.sun s p t) u := by
  apply Cell.ext
  simp only [Cell.pt_sup, Cell.pt_shift, Cell.pt_zero, pt_sun, sunPt, max_eq_left ht,
    max_eq_left (add_nonneg ht hu)]
  rw [← Place.Lat.pt_scalarLat, ← Place.Lat.pt_sup, ← Place.Lat.pt_shift]
  congr 1
  change s.strip 0 (t+u) _ _ ⊔ v.scalarLat M.hub u = _
  rw [s.strip_sup_scalar hu (by linarith)]
  simpa only [zero_add] using! (s.move_strip 0 t u M.hub (M.repCut p)).symm

theorem sun_top_strip {t} (ht : 0 ≤ t) :
    M.sun s ⊤ t = shift 0 t := by
  apply Cell.ext
  rw [Cell.pt_shift, Cell.pt_zero, pt_sun, sunPt, repCut_top, max_eq_left ht, s.strip_top]
  exact Place.Lat.pt_scalarLat _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
