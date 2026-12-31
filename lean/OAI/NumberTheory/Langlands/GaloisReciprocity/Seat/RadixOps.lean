module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Radix rectangles

Radix commutation and extension of raw reads from eventual
families by the rectangle rule.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections OrderDual
open scoped Ac

variable {R : Arith} {K : Sky} {S : Seat R K}
variable (C : R.Bundle) {p q : Nat.Primes} {u v w v' : ℝ}

theorem map_radix :
    (S.ET C v).map (S.ET C w) (S.radix C p v w) = S.radixG C p v w := by
  unfold ET radix radixG Tape.radTG
  rw [Arith.Bundle.map_tensor, Arith.Bundle.map_aid]

namespace Valid
variable (s : S.Valid)
include s

theorem radix_self (hp : p ∈ S.t.uses) (hu : 0 ≤ u) :
    S.radix C p u u = aid _ := by
  rw [radix, s.phase.tape.radT_self hp hu, tMap_aid]
  rfl

theorem radix_trans (hp : p ∈ S.t.uses) (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) :
    S.radix C p u v ≫ₐ S.radix C p v w = S.radix C p u w := by
  unfold radix
  rw [← wr_seq, s.phase.tape.radT_trans hp hu h k]

theorem radix_comm (hp : p ∈ S.t.uses) (hq : q ∈ S.t.uses)
    (hu : 0 ≤ u) (hv : u ≤ v) (hv' : u ≤ v') (e : v-u = w-v') :
    S.radix C p u v ≫ₐ S.radix C q v w = S.radix C q u v' ≫ₐ S.radix C p v' w := by
  unfold radix
  rw [← wr_seq, ← wr_seq, s.phase.tape.radT_comm hp hq hu hv hv' e]

theorem rad_self (hp : p ∈ S.t.uses) (hu : 0 ≤ u) (x) :
    S.rad C p u u x = x := by
  rw [rad, ← map_radix, s.radix_self C hp hu, Arith.Bundle.map_aid, Mor.aid_pull,
    toDual_ofDual]

theorem rad_trans (hp : p ∈ S.t.uses) (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) (x) :
    S.rad C p u v (S.rad C p v w x) = S.rad C p u w x := by
  simp only [rad, ofDual_toDual, ← Mor.seq_pull, ← map_radix, Arith.Bundle.map_seq_map,
    s.radix_trans C hp hu h k]

theorem rad_comm (hp : p ∈ S.t.uses) (hq : q ∈ S.t.uses)
    (hu : 0 ≤ u) (hv : u ≤ v) (hv' : u ≤ v') (e : v-u = w-v') (x) :
    S.rad C p u v (S.rad C q v w x) = S.rad C q u v' (S.rad C p v' w x) := by
  simp only [rad, ofDual_toDual, ← Mor.seq_pull, ← map_radix, Arith.Bundle.map_seq_map]
  rw [s.radix_comm C hp hq hu hv hv' e]

variable {r : Nat.Primes} {a b : ℝ}

theorem radWin_self (hp : p ∈ S.t.uses) (hu : 0 ≤ u) (x) :
    S.radWin C p u u r a b x = x := by
  rw [radWin, s.radix_self C hp hu, AF.map_aid, Mor.aid_pull, toDual_ofDual]

theorem radWin_trans (hp : p ∈ S.t.uses) (hu : 0 ≤ u) (h : u ≤ v) (k : v ≤ w) (x) :
    S.radWin C p u v r a b (S.radWin C p v w r a b x) = S.radWin C p u w r a b x := by
  simp only [radWin, ofDual_toDual, ← Mor.seq_pull, ← AF.map_seq, s.radix_trans C hp hu h k]

theorem radWin_comm (hp : p ∈ S.t.uses) (hq : q ∈ S.t.uses)
    (hu : 0 ≤ u) (hv : u ≤ v) (hv' : u ≤ v') (e : v-u = w-v') (x) :
    S.radWin C p u v r a b (S.radWin C q v w r a b x) =
      S.radWin C q u v' r a b (S.radWin C p v' w r a b x) := by
  simp only [radWin, ofDual_toDual, ← Mor.seq_pull, ← AF.map_seq]
  rw [s.radix_comm C hp hq hu hv hv' e]

variable {C} {F : Profile K.G} {x : S.Ink C} {W : ℝ}

/-- Independence of radix projection to any width (even very narrow). -/
theorem rad_project (hx : S.ReadAbove C F x W)
    (hp : p ∈ S.t.uses) (hq : q ∈ S.t.uses)
    (hu : 0 ≤ u) (h : u ≤ v) (h' : u ≤ v') (hv : W < v) (hv' : W < v') :
    S.rad C p u v (x v) = S.rad C q u v' (x v') := by
  let w := v + v' - u
  rw [← hx.rad hq hv (show v ≤ w by dsimp [w]; linarith),
    ← hx.rad hp hv' (show v' ≤ w by dsimp [w]; linarith)]
  exact s.rad_comm C hp hq hu h h' (by dsimp [w]; ring) _

variable (g : S.Generic)
include g

theorem exists_extension (hx : S.ReadAbove C F x W) :
    ∃ y, S.Normal C F y ∧ S.Same C x y := by
  classical
  obtain ⟨p,hp⟩ := g.usable
  let t u := max u (W+1)
  have ht (u) : W < t u := (by linarith : W < W+1).trans_le le_sup_right
  let y : S.Ink C := fun u => if F.mass < u then S.rad C p u (t u) (x (t u)) else ⊥
  have he {q u v} (hq : q ∈ S.t.uses) (hu : F.mass < u) (h : u ≤ v) (hv : W < v) :
      y u = S.rad C q u v (x v) := by
    dsimp only [y]
    rw [ite_eq_left hu]
    exact s.rad_project hx hp hq (F.mass_nonneg.trans hu.le) le_sup_left h (ht u) hv
  refine ⟨y, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro u hu
    rw [he hp hu le_sup_left (ht u)]
    exact g.rad_le_slot hp (F.mass_nonneg.trans hu.le) le_sup_left (hx.le_slot (ht u))
  · intro q u v hq hu h
    have hv := hu.trans_le h
    rw [he hq hv le_sup_left (ht v), he hq hu (h.trans le_sup_left) (ht v)]
    exact s.rad_trans C hq (F.mass_nonneg.trans hu.le) h le_sup_left _
  · intro u hu
    rw [he hp hu le_sup_left (ht u), g.split_rad hp hu.le le_sup_left (hx.le_slot (ht u))]
    exact hx.split (ht u)
  · exact fun hu => ite_eq_right hu.not_gt
  · filter_upwards [Filter.eventually_gt_atTop W, Filter.eventually_gt_atTop F.mass] with u hv hu
    rw [he hp hu le_rfl hv, s.rad_self C hp (F.mass_nonneg.trans hu.le)]

theorem extension_spec (hx : S.ReadAbove C F x W) :
    S.Normal C F (S.resize C F x) ∧
      ∀ w, max W F.mass < w → S.resize C F x w = x w := by
  have h := s.exists_extension g hx
  rw [resize, dite_eq_left h]
  obtain ⟨hy, hs⟩ := h.choose_spec
  exact ⟨hy, fun _ hw => (g.above_eq_of_same le_sup_right
    (hx.mono le_sup_left) (hy.read.mono le_sup_right) hs hw).symm⟩

end Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
