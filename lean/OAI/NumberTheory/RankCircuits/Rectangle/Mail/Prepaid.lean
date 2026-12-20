/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable {r : z.Pen p}

/-- Cleared after one stroke. -/
@[internal] def Prepaid (s : Slot) (r : z.Pen p) :=
  ((z.stroke 1).pen * r).Sends (z.plain s) (z.plain s)

/-- Address uncertainty. -/
@[internal] def draft (s : Slot) : z.soil p :=
  (z.stroke 1).pen.pull (z.baseboard s)

lemma draft_eq (s) : z.draft (p := p) s = z.stroke 7 ◃ z.plain s := by
  rw [draft,Wind.pull,baseboard,show (8:ℕˢ) = 1+7 by norm_num, stroke_add,Wind.mul,Wind.inv]

lemma base_draft (s) : z.baseboard (p := p) s ≤ z.draft s := by
  rw [draft_eq]; exact z.stroke_anti (by norm_num) _

lemma Prepaid.base {z : Boat} {r : z.Pen p} (h : z.Prepaid s r) :
    r.Sends (z.baseboard s) (z.draft s) := by
  rw [draft,←Rod.pull_iff,←Rod.mul_pull,Rod.pull_iff]
  exact (Wind.sends ..).mpr h
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha hb

lemma prepaid (k : r.Sends (z.berth s a) (z.berth s b)) : z.Prepaid s r := by
  replace k := (Wind.sends (z.ballast (-a.shift)) ..).mpr k
  rw [← berth_twist, ← berth_twist] at k
  refine Rod.Sends.mul ?_ (k.on (z.berth_shape (by standardize; exact Fin.zero_le _) (by simp) s))
  rw [← Rod.send_iff]
  refine z.one_inward hp hs ?_ (by trop)
  unfold Light; rw [Mode.shift_twist, load_add,show z.load (-a.shift) = -z.load a.shift by standardize; simp [neg_div]]; trop

end Boat
end OAI.NumberTheory.RankCircuits.Square
