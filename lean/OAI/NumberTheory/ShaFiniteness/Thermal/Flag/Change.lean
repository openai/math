module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Cover

/-!
## Changes of normalization and adding a probe
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Lab
open OAI.NumberTheory.HeckeWeil.AR Real

universe u
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X : Lab p ι L)

/-- Add a probe. -/
def kick (t : ℝ) (P : Lab p ι L) : Lab p ι L where
  x l := cadd (X.x l) (dil t (P.x l))
  cap l := (X.cap l).cadd ((P.cap l).dil _)

/-- Change normalization by score shifts. -/
def move (r c : ℝ) : Lab p ι L where
  x l := shift (X.x l) (log c / α p l - r)
  cap l := (X.cap l).shift _

lemma move_kick (t : ℝ) (P : Lab p ι L) (r c : ℝ) :
    (X.move r c).kick t P = (X.kick t P).move r c := by
  ext l
  exact cadd_shift_left ..

variable {X} {P Y : Lab p ι L} {D D' : CompleteSublattice L}

lemma Supported.mono (h : X.Supported D) (hD : D ≤ D') : X.Supported D' :=
  fun l => (h l).mono hD

lemma Supported.kick (h : X.Supported D) (hP : P.Supported D) (t : ℝ) :
    (X.kick t P).Supported D :=
  fun l => (h l).cadd ((hP l).dil _)

lemma Supported.move (h : X.Supported D) (r c : ℝ) : (X.move r c).Supported D :=
  fun l => (h l).shift _

lemma Covers.move (h : Y.Covers X) (r c : ℝ) : (Y.move r c).Covers (X.move r c) where
  root := congrArg (fun z => shift z _) h.root
  dom i j := shift_mono _ (h.dom i j)

variable (X) [Fintype ι]

lemma rebase (r : ℝ) {c : ℝ} (hc : 0 < c) :
    X.game.Rebase (X.move r c).game r c := by
  have e (l) (I : Seg L) :
      I.d ((X.move r c).μ l) = c * exp (-r * α p l) * I.d (X.μ l) := by
    unfold μ move
    rw [d_mass_shift _ (X.cap l),
      show α p l * (log c / α p l - r) = log c + -r * α p l by
        rw [mul_sub, mul_div_cancel₀ _ (α_ne p l)]; ring,
      exp_add, exp_log hc]
  refine ⟨hc, fun I => ?_, fun I => ?_⟩
  · rw [game_a, game_a, e]
    simp [div_eq_mul_inv]
  · rw [d_b, d_b, Finset.mul_expect]
    simp [e, div_eq_mul_inv]

lemma near_kick {t M : ℝ} (ht : 0 ≤ t) (h : ∀ l, InCap (-M) M (P.x l)) :
    X.game.Near (X.kick t P).game (t * M) := by
  refine near _ _ _ (fun l => ?_) (fun l => ?_)
  · rw [← cadd_anchor, ← mul_neg]
    exact cadd_mono le_rfl ((h l).dil ht).1
  · rw [← cadd_anchor]
    exact cadd_mono le_rfl ((h l).dil ht).2

end OAI.NumberTheory.ShaFiniteness.Thermal.Lab
