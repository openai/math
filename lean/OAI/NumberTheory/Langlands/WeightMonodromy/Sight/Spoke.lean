module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cell
public import OAI.NumberTheory.Langlands.AR.Hom.HomBasic

/-!
# Moving along a spoke

Compatibility of windows, row maps, clocks and passive operators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open scoped Ac

variable {Ω Ξ I : Type} {n : I → ℝ} {R S : AR n}
  {v : I} {x y : R.C}

/-- Exact rebase as rank hom. -/
def rebaseRH {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF C D} {r : ℝ} (h : F.Scales r) {A A'} (e : IsoA (F A) A') :
    RankHom (Sb A) (Sb A') where
  toFun := F.rebase e
  scale := r
  scale_nonneg := h.nonneg
  rk_apply' := h.rebase_sb e
  map_top' := F.rebase_top e
  map_bot' := F.rebase_bot e
  map_sup' := h.exact.rebase_sup e
  map_inf' := h.exact.rebase_inf e

def isoRH {C : Ac} [Abel C] [Measured C] {A B : C} (e : IsoA A B) :
    RankHom (Sb A) (Sb B) where
  toFun := e.hom.push
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' := by
    intro u; rw [one_mul]; exact Length.sb_push_monic _ e.hom_monic u
  map_top' := by rw [Mor.push_top, e.hom_epic.range]
  map_bot' := e.hom.push_bot
  map_sup' := e.hom.push_sup
  map_inf' := e.hom_monic.push_inf

section Move

variable (c : R.Stationary) (t : ℝ)

def transportIso (v x a b) :
    IsoA (c.shift v t (R.win v x a b)) (R.win v x (a+t) (b+t)) :=
  ((c.iso v t).app x).seg a b

variable {a b : ℝ}

theorem transport_eq (u : Sb (R.win v x a b)) :
    (c.clock v x).move t u = (c.shift v t).rebase (transportIso c t v x a b) u :=
  c.move_eq v x t u

theorem transport_push (u : Sb (R.win v x a b)) (f : Mor x y) :
    (c.clock v y).move t ((((R.win v).map f).seg a b).push u) =
      (((R.win v).map f).seg _ _).push ((c.clock v x).move t u) := by
  rw [transport_eq, transport_eq]
  exact (c.shift_exact v t).rebase_push
    (congrArg (fun g => g.seg a b) ((c.iso v t).natural f)) u

theorem sync (v : I) (f : Mor x y) :
    Win.Sync (c.clock v x) (c.clock v y) ((R.win v).map f) :=
  fun t _ _ u => (transport_push c t u f).ge

def transport (v x a b) :
    RankHom (Sb (R.win v x a b)) (Sb (R.win v x (a+t) (b+t))) where
  toFun := (c.clock v x).move t
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' := by intro u; rw [one_mul]; exact (c.clock v x).len_move t u
  map_top' := by rw [transport_eq, AF.rebase_top]
  map_bot' := by rw [transport_eq, AF.rebase_bot]
  map_sup' := by
    intros; simp only [transport_eq]; exact (c.shift_exact v t).rebase_sup ..
  map_inf' := by
    intros; simp only [transport_eq]; exact (c.shift_exact v t).rebase_inf ..

end Move

variable (P : AR.Passive (Ω × Ξ) R S)

theorem transport_spoke (d : S.Stationary) (t : ℝ) {a b : ℝ}
    (u : Sb (XP P v x a b)) (g : Panel.Gen (Ω × Ξ)) :
    (transport d t v (P.row x) a b) ((spoke P v x g a b).push u) =
      (spoke P v x g _ _).push ((transport d t v (P.row x) a b) u) :=
  transport_push d t u _

abbrev along (v) (f : Mor x y) : Mor (XP P v x) (XP P v y) :=
  (S.win v).map (P.row.map f)

theorem along_spoke (v) (f : Mor x y) (g : Panel.Gen (Ω × Ξ)) (a b) :
    spoke P v x g a b ≫ₐ (along P v f).seg a b =
      (along P v f).seg a b ≫ₐ spoke P v y g a b := by
  simp only [spoke, along, ← Mor.seg_seq, ← AF.map_seq, (P.rowOp g).natural f]

variable {P} {L : Panel.Law (Ω × Ξ)} (hp : P.Valid L)
include hp

theorem push_along (f : Mor x y) {a b} (u : Sb (R.win v x a b)) :
    ((along P v f).seg a b).push (P.winSub v u) =
      P.winSub v ((((R.win v).map f).seg a b).push u) :=
  (hp.winSub_push f u).symm

theorem pull_along (f : Mor x y) {a b} (u : Sb (R.win v y a b)) :
    ((along P v f).seg a b).pull (P.winSub v u) =
      P.winSub v ((((R.win v).map f).seg a b).pull u) :=
  (hp.winSub_pull f u).symm

theorem ker_along (f : Mor x y) (a b) :
    ((along P v f).seg a b).ker = P.winSub v (((R.win v).map f).seg a b).ker := by
  rw [← Mor.pull_bot, ← Mor.pull_bot, ← pull_along hp, P.winSub_bot]

theorem range_along (f : Mor x y) (a b) :
    ((along P v f).seg a b).range = P.winSub v (((R.win v).map f).seg a b).range := by
  rw [← Mor.push_top, ← Mor.push_top, ← push_along hp, P.winSub_top]

theorem monic_along {f : Mor x y} {a b} (h : (((R.win v).map f).seg a b).Monic) :
    ((along P v f).seg a b).Monic := by
  rw [Mor.monic_iff_ker, ker_along hp, h.ker, P.winSub_bot]

theorem epic_along {f : Mor x y} {a b} (h : (((R.win v).map f).seg a b).Epic) :
    ((along P v f).seg a b).Epic := by
  rw [Mor.epic_iff_range, range_along hp, h.range, P.winSub_top]

def leftHom (v x) (w : PosReal) :
    RankHom (Win.Raw (R.win v x) w) (Win.Raw (XP P v x) w) :=
  rebaseRH (hp.loc v) (P.winIso v x 0 w)

theorem left_apply {w} (u : Win.Raw (R.win v x) w) :
    leftHom hp v x w u = leftRaw P v x u := rfl

theorem rk_left {w} (u : Win.Raw (R.win v x) w) : rk (leftRaw P v x u) = rk u :=
  ((leftHom hp v x w).rk_apply u).trans (one_mul _)

theorem gap_left {w} (u u' : Win.Raw (R.win v x) w) :
    gap (leftRaw P v x u) (leftRaw P v x u') = gap u u' :=
  ((leftHom hp v x w).gap_apply u u').trans (one_mul _)

omit hp
variable (P)

/-- Move back from the extended window to extension of the window. -/
def rewind (v x a b) :
    RankHom (Sb (XP P v x a b)) (Sb (P.loc v (R.win v x a b))) :=
  isoRH (P.winIso v x a b).symm

theorem rewind_eq {a b} (u : Sb (XP P v x a b)) :
    rewind P v x a b u = (P.winIso v x a b).inv.push u := rfl

theorem rewind_spoke {a b} (u : Sb (XP P v x a b)) (g : Panel.Gen (Ω × Ξ)) :
    rewind P v x a b ((spoke P v x g a b).push u) =
      ((P.locOp v g).app _).push (rewind P v x a b u) := by
  have h : (P.locOp v g).app (R.win v x a b) ≫ₐ (P.winIso v x a b).hom =
      (P.winIso v x a b).hom ≫ₐ spoke P v x g a b :=
    (P.op g).winIso_sq ..
  rw [IsoA.seq_hom_eq_iff, Mor.seq_assoc] at h
  rw [rewind_eq, rewind_eq, ← Mor.seq_push, ← Mor.seq_push,
    (P.winIso v x a b).hom_seq_eq_iff.mp h.symm]

theorem rewind_winSub {a b} (u : Sb (R.win v x a b)) :
    rewind P v x a b (P.winSub v u) = (P.loc v).sub u := by
  rw [P.winSub_eq, rewind_eq, AF.rebase, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
