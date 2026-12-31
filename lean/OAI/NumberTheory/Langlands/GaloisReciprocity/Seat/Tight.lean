module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Cancel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Loss
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Individual lens lengths

Fix a read X and an evaluation. The quantity k is length of intersection
of specialized X with a specified aperture. Here we set up its elementary
calculus, in preparation for additivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections

variable {R : Arith} {K : Sky} {S : Seat R K} {p : Nat.Primes}

structure Tight (P : S.Peeler) (e : S.P.Eval p) (C : R.Bundle) where
  h : S.Rehearsal P p
  pane : S.PaneLaw
  F : Profile K.G
  X : S.Ink C
  read : S.Read C F X
  peels (H) : P.Rel H X X

namespace Tight
variable {P : S.Peeler} {C : R.Bundle} {e : S.P.Eval p}
variable (t : Tight P e C)

def occ := S.occ C t.F t.X

def r := t.occ.mass

lemma r_nonneg : 0 ≤ t.r := t.occ.mass_nonneg

def sp (a b w : ℝ) := S.sp C w p a b (t.X w)

def val (G : Profile K.G) (a b w : ℝ) :=
  e.elength (t.sp a b w ⊓ S.aper C w p a b G)

/-- Length function, calculated at a jointly broad width. -/
def k (G : Profile K.G) (a b : ℝ) := t.val G a b (t.F.mass + G.mass + 1)

lemma k_nonneg (G a b) : 0 ≤ t.k G a b := e.elength_nonneg _

variable {G : Profile K.G} {w a b c : ℝ} {j : ℤ}

private lemma val_base {w'} (hw : t.F.mass + G.mass < w) (le : w ≤ w') :
    t.val G a b w' = t.val G a b w := by
  have u := t.h.base_read (a:=a) (b:=b) t.read
    ((le_add_of_nonneg_right G.mass_nonneg).trans_lt hw)
  have i : t.F.toFun ≤ᵐ[K.κ] (t.F+G).toFun := .of_forall fun _ =>
    le_add_of_nonneg_right (G.nonneg _)
  have j : G.toFun ≤ᵐ[K.κ] (t.F+G).toFun := .of_forall fun _ =>
    le_add_of_nonneg_left (t.F.nonneg _)
  rw [← Profile.mass_add] at hw
  exact t.h.base_length ((t.h.base_mono u i hw.le).inf (t.h.base_aper j hw.le)) le e

lemma k_eq (hw : t.F.mass + G.mass < w) :
    e.elength (t.sp a b w ⊓ S.aper C w p a b G) = t.k G a b := by
  rcases le_total w (t.F.mass + G.mass + 1) with i | i
  · exact (t.val_base hw i).symm
  · exact t.val_base (lt_add_one _) i

lemma len_sp [Arith.EvalRank] (hw : t.F.mass < w) :
    e.elength (t.sp a b w) = Arith.width a b * t.r := by
  rw [sp, t.h.station_rehearsal.elength_sp, t.h.rk_read t.read hw]
  rfl

lemma sp_le (hw : t.F.mass < w) : t.sp a b w ≤ S.aper C w p a b t.F :=
  t.h.station_rehearsal.sp_mono _ _ _ _ (t.read.le_slot hw)

section
variable [Arith.EvalRank]

lemma k_le (G a b) : t.k G a b ≤ Arith.width a b * t.r := by
  obtain ⟨w,hw⟩ := exists_gt (t.F.mass + G.mass)
  have i := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  rw [← t.k_eq hw, ← t.len_sp i]
  exact e.elength_mono inf_le_left

lemma k_cross (tw : Twin K p j t.F G) (cr : S.Cross p j e t.F G (b-a)) :
    Arith.width a b * t.r ≤ t.k G a b := by
  obtain ⟨w,hw⟩ := exists_gt (t.F.mass + G.mass)
  have i := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  rw [← t.k_eq hw, ← t.len_sp i]
  exact (e.ele_of_le (t.sp_le i)).trans (t.h.cross C t.h.hp tw hw.le cr)

end

section Prefix

variable (i : a ≤ b)
include i

private lemma mark (S : Seat R K) (C w p c) :
    S.mark C w p a c (c-b) = S.slide C w p b c a c ⊤ := by
  rw [Seat.mark, sub_sub_cancel, max_eq_right i]

include t

private lemma len_pre (x y : S.Ecut C w) :
    e.elength ((S.sp C w p a c x ⊓ S.sp C w p a c y) ⊓ S.mark C w p a c (c-b)) =
      e.elength (S.sp C w p b c x ⊓ S.sp C w p b c y) := by
  have s := t.h.station_rehearsal
  rw [← (S.fast_slide C w p i c (_ ⊓ _)).elength e,
    (S.fast_slide _ _ _ i _ ⊤).inf le_top le_top,
    s.slide_sp _ _ i le_rfl, s.slide_sp _ _ i le_rfl,
    inf_inf_inf_comm, inf_idem, mark i]

lemma len_prefix [Arith.EvalRank] (hw : t.F.mass < w) :
    e.elength (t.sp a c w ⊓ S.mark C w p a c (c-b)) =
      Arith.width b c * t.r := by
  have h := t.len_pre (c:=c) i (t.X w) (t.X w)
  simp only [inf_idem] at h
  exact h.trans (t.len_sp hw)

lemma k_prefix (hw : t.F.mass + G.mass < w) :
    e.elength ((t.sp a c w ⊓ S.mark C w p a c (c-b)) ⊓ S.aper C w p a c G) =
      t.k G b c := by
  rw [inf_right_comm, ← t.k_eq hw]
  exact t.len_pre i _ _

private lemma k_inc (G : Profile K.G) : t.k G b c ≤ t.k G a c := by
  obtain ⟨w,hw⟩ := exists_gt (t.F.mass + G.mass)
  rw [← t.k_prefix i hw, ← t.k_eq hw]
  exact e.elength_mono (inf_le_inf inf_le_left le_rfl)

private lemma k_dec (tw : Twin K p j t.F G) (tall : S.Tall p j e t.F G (c-b)) :
    t.k G a c ≤ t.k G b c := by
  obtain ⟨w,hw⟩ := exists_gt (t.F.mass + G.mass)
  have tall' := tall.mono' (sub_le_sub_left i c)
  have confinement : e.ele (S.lens C w p a c t.F G) (S.mark C w p a c (c-b)) := by
    refine le_of_eq ?_
    calc
      _ = e.elength (S.lens C w p b c t.F G) := by
        rw [t.h.lens C t.h.hp tw hw.le tall', t.h.lens C t.h.hp tw hw.le tall]
      _ = _ := (t.len_pre i _ _).symm
  have m := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  rw [← t.k_eq hw, ← t.k_prefix i hw, inf_right_comm]
  exact (e.ele_of_le (inf_le_inf (t.sp_le m) le_rfl)).trans confinement

end Prefix

/-- Length is fixed once the window is long enough (right endpoint fixed). -/
lemma k_full (tw : Twin K p j t.F G) (tall : S.Tall p j e t.F G (c-b)) (a : ℝ) :
    t.k G a c ≤ t.k G b c := by
  rcases le_total a b with i|i
  · exact t.k_dec i tw tall
  exact t.k_inc i G

lemma k_suffix [Arith.EvalRank] (i : a ≤ b) (j : b ≤ c)
    (hw : t.F.mass + G.mass < w) :
    e.elength (t.sp a c w ⊓ (S.aper C w p a c G ⊔ S.mark C w p a c (c-b))) =
      t.k G a b + Arith.width b c * t.r := by
  have ker : S.slideBack C w p a c a b ⊥ = S.mark C w p a c (c-b) := by
    rw [mark i, Station.slide_ker i j]
  have f := S.ferry_slide C w p a c a b
  have s := t.h.station_rehearsal
  have image : S.slide C w p a c a b
      (t.sp a c w ⊓ (S.aper C w p a c G ⊔ S.mark C w p a c (c-b))) =
      t.sp a b w ⊓ S.aper C w p a b G := by
    rw [← ker, ← f.gc.u_l, f.gc.l_inf_u, s.slice_aper i j]
    unfold sp
    rw [s.slice_sp _ _ i j]
  have m := (le_add_of_nonneg_right G.mass_nonneg).trans_lt hw
  rw [← t.k_eq hw, ← image, f.elength_eq, ker, inf_assoc,
    inf_eq_right.mpr (le_sup_right (a:=S.aper C w p a c G) (b:=S.mark C w p a c (c-b))),
    t.len_prefix i m, sub_add_cancel]

end Tight
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
