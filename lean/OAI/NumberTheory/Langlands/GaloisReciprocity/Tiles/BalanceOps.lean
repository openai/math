module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pressure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Beam.Thin
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.Logic.Langlands.Pulse.GlimRules

/-!
# Balanced lenses

`LensKit` packages hypotheses ensuring both beam families are balanced.
Obtained for bands in full (Fast) pools and at matched stations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Real Logic.Langlands.Pulse

section

variable {K : Sky} {S : Static} {ι : Type} [Fintype ι]

def weights (D : ι → Shot) (X Y : Shape K) (den : ℝ) (i : ι) : ℝ :=
  (D i).area X Y / den

/-- Lenses in balance. -/
structure LensKit (F : Surface K S) (D : ι → Shot) (X Y : Shape K) (den ε : ℝ) : Prop where
  law : F.Sound
  on (i) : (D i).On X Y
  pos : 0 < den
  err : 0 ≤ ε
  balance : Balanced F D X Y den ε

namespace LensKit

variable {F : Surface K S} {D : ι → Shot} {X Y : Shape K} {den ε : ℝ}
variable (h : LensKit F D X Y den ε)
include h

lemma nonneg (i) : 0 ≤ weights D X Y den i :=
  div_nonneg ((D i).area_nonneg X Y) h.pos.le

lemma ranked :
    (∑ i, weights D X Y den i * (F.lens (D i) X Y).screen.rank) =
      ∑ i, weights D X Y den i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases ((D i).area_nonneg X Y).eq_or_lt with e | e
  · simp [weights,← e]
  · rw [(h.law.lens_rank (h.on i)).mpr e,mul_one]

lemma left : Beam.Balanced (fun i => F.left (D i) X Y) (weights D X Y den) ε where
  nonneg := h.nonneg
  c_nonneg := add_nonneg zero_le_one h.err
  bound := h.balance.left
  δ_nonneg := h.err
  lower := h.ranked.symm ▸
    (sub_le_sub (F.slot X).rank_le_one (le_refl ε)).trans h.balance.total

lemma right : Beam.Balanced (fun i => F.right (D i) X Y) (weights D X Y den) ε where
  nonneg := h.nonneg
  c_nonneg := add_nonneg zero_le_one h.err
  bound := h.balance.right
  δ_nonneg := h.err
  lower := h.ranked.symm ▸
    (sub_le_sub (F.slot Y).rank_le_one (le_refl ε)).trans h.balance.total

lemma total : |(∑ i, weights D X Y den i) - 1| ≤ ε := by
  have lo : 1 - ε ≤ ∑ i, weights D X Y den i := h.balance.total
  refine abs_sub_le_iff.mpr ⟨?_,by linarith⟩
  have b := h.left.toThin.rk_le (⊤ : (F.slot X).Cut finiteKit.unit)
  simp only [Beam.cut_top, Rack.rk_top, h.ranked] at b
  nlinarith [(F.slot X).rank_le_one,h.err]

end LensKit
end

def poolErr (s : Side) (b c : Band) : ℝ :=
  exp (-(Band.gap s b c) / 3) / (b.w * c.w)

theorem pool_kit (L : Mill) (h : L.Works) (s t : Side) (ht : s.flip = t)
    {b c : Band} (hb : b.Good) (hc : c.Good) (P : Finset Nat.Primes)
    (hg : L.threshold ≤ Band.gap s b c) (hp : Covers L.K P (Band.gap s b c)) :
    LensKit L.F (spray s P) (b.shape L.D s) (c.shape L.D t) (b.m * c.m) (poolErr s b c) := by
  subst t
  exact {
    law := h.sound
    on i := ⟨(hp.spray s).valid i,hb.short ..,hc.short ..⟩
    pos := mul_pos hb.mp hc.mp
    err := div_nonneg (exp_pos _).le (mul_pos hb.wp hc.wp).le
    balance := h.law.pooled s hb hc P hp hg
  }

theorem ratio_product (s t : Side) (ht : s.flip = t) {b c : Band}
    (hb : b.Good) (hc : c.Good) :
    exp (-(Band.gap s b c)) = (b.other s / c.m) * (c.other t / b.m) := by
  have hb0 := hb.mp.ne'
  have hc0 := hc.mp.ne'
  subst t
  cases s <;>
    simp only [Band.gap, Side.flip, Band.other, sub_eq_add_neg,exp_add,exp_neg]
  all_goals field_simp

variable [Scope]

lemma neg_of_power {s x : HR} {n : ℕ} (h : Negligible s (x ^ n)) :
    Negligible s x := by
  by_contra hx
  have hx0 : x ≠ 0 := fun e => hx (e.symm ▸ negligible_zero)
  rw [negligible_iff (pow_ne_zero _ hx0), ← inv_pow] at h
  exact h ((moderate_inv hx).pow _)

variable [Clock] {L : ∀ [Tick], Mill}
variable {s t : ∀ [Tick], Side} {b c : ∀ [Tick], Band} {P : ∀ [Tick], Finset Nat.Primes}

theorem Fast.kit (h : Fast L s t b c P) (hw : Often L.Works)
    (hb : Bench L s b) (hc : Bench L t c) :
    Often (LensKit L.F (spray s P) (b.shape L.D s) (c.shape L.D t)
      (b.m * c.m) (poolErr s b c)) := by
  pulse [hw,h.opp,hb.good,hc.good,h.threshold,h.covers] with a b c d e f
  exact pool_kit _ a _ _ b c d _ e f

theorem Fast.gap (h : Fast L s t b c P) (hb : Bench L s b) (hc : Bench L t c) :
    Negligible fuel (glim (exp (-(Band.gap s b c)))) := by
  have : glim (exp (-(Band.gap s b c))) =
      glim (b.other s / c.m) * glim (c.other t / b.m) := by
    pulse [h.opp,hb.good,hc.good] with a b c; exact ratio_product _ _ a b c
  rw [this]
  exact h.left.mul_moderate h.right.moderate

theorem Fast.err (h : Fast L s t b c P) (hb : Bench L s b) (hc : Bench L t c) :
    Negligible fuel (glim (poolErr s b c)) := by
  unfold poolErr
  rw [glim_div,glim_mul, div_eq_mul_inv, mul_inv, ← glim_inv, ← glim_inv]
  refine Negligible.mul_moderate ?_
    (credit.subpower.moderate.trans (hb.width.mul hc.width))
  apply neg_of_power (n := 3)
  have : glim (exp (-(Band.gap s b c) / 3)) ^ 3 = glim (exp (-(Band.gap s b c))) := by
    pulse
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [this]
  exact h.gap hb hc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
