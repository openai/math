module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Level
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Admit
import Mathlib.Tactic.LinearCombination

/-!
# Pairing with test points

The positive point of a bounded-level subgroup can be paired with
any positive or negative good-body point. This uses an adapted press
with subgroup reading **exactly** on it. The result is in terms of
visible level of the sum body. In particular pairing is nonnegative
against positive points, and zero against negative points hiding in
the kernel.

We also collect elementary facts on the full reading and its opposite.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {I J : Tags} {T V : Tube.{0}}

namespace Sheet

section

variable {Q : Paper} (S : Sheet T Q I)

variable (r s : Read Q I)

theorem lit_diag :
    S.ev (lit r) ⬝ S.ev (lit r) = S.price (fun n i => (r n i).part.mass) :=
  S.pair_price (budget_lit _) (budget_lit _) (fun _ _ m => m.book.pairing_of_le le_rfl)

theorem dark_diag :
    S.ev (dark r) ⬝ S.ev (dark r) = S.price (fun n i => (r n i).hidden) := by
  rw [S.diag (budget_dark _)]
  exact congrArg S.price (funext fun _ => funext fun _ => Reading.energy_negPoint' _)

theorem lit_of_le {r s : Read Q I} (h : r ≤ s) :
    S.ev (lit r) ⬝ S.ev (lit s) = S.ev (lit r) ⬝ S.ev (lit r) := by
  rw [lit_diag]
  exact S.pair_price (budget_lit _) (budget_lit _) (fun n i m => m.book.pairing_of_le (h n i))

theorem dark_lit :
    S.ev (dark r) ⬝ S.ev (lit s) =
      S.ev (lit r) ⬝ S.ev (lit s) - S.ev (lit s) ⬝ S.ev (lit s) := by
  rw [S.lit_diag s, S.pair (budget_dark _) (budget_lit _),
    S.pair (budget_lit _) (budget_lit _)]
  change _ = _ - S.avg _
  rw [← map_sub]
  exact congrArg S.avg (funext fun _ => funext fun _ => funext fun m =>
    m.book.pairing_negPoint ..)

theorem dark_dark :
    S.ev (dark r) ⬝ S.ev (dark s) =
      S.ev (dark r) ⬝ S.ev (lit s) + S.ev (dark r) ⬝ S.ev (dark r) := by
  rw [S.dark_diag r, S.pair (budget_dark _) (budget_dark _),
    S.pair (budget_dark _) (budget_lit _)]
  change _ = _ + S.avg _
  rw [← map_add]
  exact congrArg S.avg (funext fun _ => funext fun _ => funext fun m =>
    m.book.pairing_negPoint₂ ..)

theorem lit_full : S.ev (lit r) ⬝ S.full = S.ev (lit r) ⬝ S.ev (lit r) :=
  S.lit_of_le le_top

theorem dark_back : S.ev (dark r) ⬝ S.back = S.ev (dark r) ⬝ S.ev (dark r) := by
  rw [back, dark_dark, dark_lit, pr_comm (S.ev (lit r)), S.lit_of_le bot_le, sub_self, zero_add]

theorem full_diag : S.full ⬝ S.full = Q.entropy := by
  rw [full, lit_diag, Paper.entropy, ← S.price_plain]
  refine congrArg S.price (funext fun n => funext fun i => ?_)
  have h := (⊤ : Reading (Q.Ω n)).mass_add_hidden
  rwa [Reading.hidden_top, add_zero] at h

theorem back_diag : S.back ⬝ S.back = Q.entropy := by
  rw [back, dark_diag, Paper.entropy, ← S.price_plain]
  exact congrArg S.price (funext fun _ => funext fun _ => Reading.hidden_bot)

theorem parallel {x : Ink Q I} (h : Budgeted x) :
    S.ev x ⬝ S.full + S.ev x ⬝ S.back = 0 := by
  rw [full, back, S.pair h (budget_lit _), S.pair h (budget_dark _),
    ← map_add, ← map_zero S.avg]
  refine congrArg S.avg (funext fun n => funext fun i => funext fun m => ?_)
  change pairing (m.book (x n i)) (m.book (⊤ : Reading _).point) +
    pairing (m.book (x n i)) (m.book (⊥ : Reading _).negPoint) = 0
  obtain ⟨ι, _, p, u, he⟩ := (x n i).exists_page
  rw [he, Reading.point_top, Reading.negPoint_bot, ← p.point_one,
    ← p.point_const, Book.pairing_point, Book.pairing_point]
  change _ + m.book.rate * p.dot u (-1) = _
  rw [Page.dot_neg_right, mul_neg, add_neg_cancel]

theorem opposite : Near (S.full + S.back) 0 := by
  have h : S.full ⬝ S.full + S.full ⬝ S.back = 0 := S.parallel (budget_lit _)
  rw [full_diag] at h
  rw [near_iff, add_self_pr, full_diag, back_diag, pr_zero, pr_zero]
  linear_combination 2 * h

variable {S} {D : Sheet T Q J} {f : Route I J}

theorem Finer.full (h : S.Finer D f) : Near D.full S.full := h.near (budget_lit _)

theorem Finer.back (h : S.Finer D f) : Near D.back S.back := h.near (budget_dark _)

theorem Finer.parallel (h : S.Finer D f) {x : Ink Q I} (hx : Budgeted x) :
    S.ev x ⬝ D.full + S.ev x ⬝ D.back = 0 := by
  rw [Sheet.full, Sheet.back, pr_comm, h.pair (budget_lit _) hx,
    pr_comm (S.ev x), h.pair (budget_dark _) hx, pr_comm,
    pr_comm _ (S.ev x)]
  exact S.parallel hx

variable {S' : Sheet V Q I} {g : Beam T V}

theorem Copies.full (h : S.Copies g S') : Near (g S.full) S'.full := h (budget_lit _)

theorem Copies.back (h : S.Copies g S') : Near (g S.back) S'.back := h (budget_dark _)

end

variable {P : Pad} (S : Sheet T P.paper I)

theorem full_flag : S.full = S.flag ⊥ := by
  unfold full flag pos
  rw [show (blanket (⊥ : Kernel P) : Pack P I) = 0 from pack_bot, scan_zero]

theorem flag_of_le {R K : Kernel P} (h : R ≤ K) : S.flag K ⬝ S.flag R = weight K := by
  rw [← S.flag_diag K]
  exact S.lit_of_le (sense_antitone (show (plain R : Subpack P I) ≤ plain K from fun n _ => h n))

theorem flag_full (R : Kernel P) : S.flag R ⬝ S.full = weight R := by
  rw [S.full_flag, S.flag_of_le bot_le]

theorem flag_back (R : Kernel P) : S.flag R ⬝ S.back = -weight R := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← S.flag_full R]
  exact S.parallel (budget_lit _)

theorem pair_read (p : Press P.paper I) {A B : Pack P I} {a b : p.Window}
    (ha : p.Depicts a A) (hb : p.Depicts b B) :
    S.ev (lit (p.read a)) ⬝ S.ev (lit (p.read b)) = S.level (A+B) := by
  rw [← S.price_mass (ha.add hb).hides]
  exact S.pair_price (budget_lit _) (budget_lit _)
    (fun n i m => m.book.pairing_read (p.page n i) (a n i) (b n i))

/-- Positive flag paired against positive body point (possibly growing). -/
theorem flag_pos {R : Kernel P} (hR : Bd (S.flag R)) {A : Pack P I} (ha : Good A) :
    S.flag R ⬝ S.pos A = S.level (blanket R + A) := by
  obtain ⟨p, v, _, dep, exactR⟩ := adapt {blanket R} {A} (by simp) (by simp)
    IsChain.singleton IsChain.singleton (by simp [ha, good_blanket])
  have da := dep A (by simp)
  have e : p.read (v (blanket R)) = sense (plain R) := exactR _ rfl
  rw [(da.hides.pos S).pr' hR]
  change S.ev (lit (sense (plain R))) ⬝ _ = _
  rw [← e]
  exact S.pair_read p (dep _ (by simp)) da

/-- Positive flag paired against negative body point. -/
theorem flag_neg {R : Kernel P} (hR : Bd (S.flag R)) {A : Pack P I} (ha : Good A) :
    S.flag R ⬝ S.neg A = S.level (blanket R + A) - weight R := by
  rw [← S.flag_pos hR ha, ← S.flag_diag R, pr_comm, pr_comm _ (S.pos A)]
  exact S.dark_lit _ _

variable {S} {D : Sheet T P.paper J} {f : Route I J}
variable {R : Kernel P} {A : Pack P I}

theorem Finer.flag_pair (h : S.Finer D f) (R : Kernel P)
    {x : Ink P.paper I} (hx : Budgeted x) :
    D.flag R ⬝ S.ev x = S.flag R ⬝ S.ev x :=
  h.pair (budget_lit _) hx

theorem Finer.flag_pos (h : S.Finer D f) (hR : Bd (D.flag R)) (ha : Good A) :
    D.flag R ⬝ S.pos A = S.level (blanket R + A) := by
  rw [Sheet.pos, h.flag_pair _ (budget_lit _)]
  exact S.flag_pos ((h.flag R).symm.bd hR) ha

theorem Finer.flag_pos_nonneg (h : S.Finer D f) (hR : Bd (D.flag R)) (ha : Good A) :
    0 ≤ D.flag R ⬝ S.pos A := by
  rw [h.flag_pos hR ha]; exact S.level_nonneg _

theorem Finer.flag_neg (h : S.Finer D f) (hR : Bd (D.flag R)) (ha : Good A) :
    D.flag R ⬝ S.neg A = S.level (blanket R + A) - weight R := by
  rw [Sheet.neg, h.flag_pair _ (budget_dark _)]
  exact S.flag_neg ((h.flag R).symm.bd hR) ha

theorem Finer.flag_neg_zero (h : S.Finer D f) (hR : Bd (D.flag R)) (ha : Good A)
    (hle : A ≤ blanket R) :
    D.flag R ⬝ S.neg A = 0 := by
  have he : blanket R + A = blanket R :=
    le_antisymm (add_le_blanket le_rfl hle) (fun _ _ => Body.le_add_right ..)
  rw [h.flag_neg hR ha, he, S.level_blanket, sub_self]

end Sheet

namespace Press.Has

variable {Q : Paper} {p : Press Q I} {S : Sheet T Q I} {x y z : Pt T} {u v w : p.Coords}

theorem bd (h : p.Has S x u) (hq : Modest Q) : Bd x :=
  h.near.bd (S.bd_ev hq h.budget)

/-- Pairing on a press in the small regime. -/
theorem pair (hx : p.Has S x u) (hy : p.Has S y v) (hq : Modest Q) :
    x ⬝ y = S.price (fun n i => (p.page n i).dot (u n i) (v n i)) := by
  rw [hx.near.pr (hy.bd hq), hy.near.pr' (S.bd_ev hq hx.budget)]
  exact S.pair_price hx.budget hy.budget
    (fun n i m => m.book.pairing_point (p.page n i) _ _)

theorem add_pr (hx : p.Has S x u) (hy : p.Has S y v) (hz : p.Has S z w) (hq : Modest Q) :
    (x+y) ⬝ z = x ⬝ z + y ⬝ z := by
  rw [(hx.add hy).pair hz hq, hx.pair hz hq, hy.pair hz hq, ← map_add]
  exact congrArg S.price (funext fun _ => funext fun _ => Page.dot_add_left ..)

theorem pr_add (hx : p.Has S x u) (hy : p.Has S y v) (hz : p.Has S z w) (hq : Modest Q) :
    x ⬝ (y+z) = x ⬝ y + x ⬝ z := by
  rw [pr_comm, hy.add_pr hz hx hq, pr_comm x, pr_comm x]

end Press.Has

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
