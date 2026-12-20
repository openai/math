module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsAdd

/-!
# Mirror grid

Two step flags with reversed complementary levels are opposite.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Levels
open OAI.NumberTheory.HeckeWeil.AR

variable (g : Levels)

@[implicit_reducible] def mirror : Levels where
  n := g.n
  val i := -g i.rev
  strictMono := fun _ _ h => neg_lt_neg (g.strictMono (Fin.rev_lt_rev.mpr h))

lemma mirror_val (i) : g.mirror i = -g i.rev := rfl

@[simp] lemma mirror_lo : g.mirror.lo = -g.hi := by rw [lo, mirror_val, Fin.rev_zero]; rfl

@[simp] lemma mirror_hi : g.mirror.hi = -g.lo := by rw [hi, mirror_val, Fin.rev_last]; rfl

@[simp] lemma mirror_jump (i) : g.mirror.jump i = g.jump i.rev := by
  rw [jump, jump, mirror_val, mirror_val, Fin.rev_succ, Fin.rev_castSucc, neg_sub_neg]

lemma sum_mirror (f : Fin g.mirror.n → ℝ) :
    ∑ i, g.mirror.jump i * f i = ∑ i : Fin g.n, g.jump i * f i.rev := by
  rw [← Equiv.sum_comp Fin.revPerm]
  simp
  rfl

variable {X : Type*} [Flags X] {x y : X}

structure Mirror (x y : X) : Prop where
  supports : g.Supports x
  supports' : g.mirror.Supports y
  compl (i : Fin g.n) : IsCompl (cut x (g i.succ)) (cut y (g.mirror i.rev.succ))

variable [CutTheory X] {g}

lemma Mirror.trace_sum (h : g.Mirror x y) : len x + len y = 0 := by
  rw [h.supports.len_eq, h.supports'.len_eq, sum_mirror, mirror_lo,
    add_add_add_comm, ← Finset.sum_add_distrib]
  have e (i : Fin g.n) : len (cut x (g i.succ)) + len (cut y (g.mirror i.rev.succ)) = rate X := by
    rw [← len_val, (h.compl i).sup_eq_top, (h.compl i).inf_eq_bot, len_bot, len_top,
      total_obj, zero_add]
  simp_rw [← mul_add, e, ← Finset.sum_mul, g.sum_jump]
  ring

lemma Mirror.cadd_eq [ScoreTheory X] (h : g.Mirror x y) : cadd x y = 0 := by
  refine eq_of_len_eq ?_ (by rw [len_cadd, h.trace_sum, len_zero])
  rw [← anchor_zero, le_anchor_iff]
  intro t ht
  rw [h.supports.cut_cadd]
  refine bot_unique (iSup_le fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    rw [val_zero, h.supports'.hi (by rw [mirror_hi]; linarith)]
    exact inf_le_right
  | succ i =>
    let s := min (t - g i.succ) (g.mirror i.rev.succ)
    have l : g.mirror i.rev.castSucc < s :=
      lt_min (by rw [mirror_val, Fin.rev_castSucc, Fin.rev_rev]; linarith)
        (g.mirror.lt_succ i.rev)
    refine le_trans (inf_le_inf le_rfl (antitone_cut y (min_le_left _ (g.mirror i.rev.succ)))) ?_
    rw [h.supports'.gap i.rev l (min_le_right ..), (h.compl i).inf_eq_bot]

end OAI.NumberTheory.ShaFiniteness.Levels
