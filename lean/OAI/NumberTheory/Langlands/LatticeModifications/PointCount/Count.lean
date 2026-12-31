module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lower
import OAI.NumberTheory.Langlands.LatticeModifications.Convex
import Mathlib.Tactic.Linarith

/-!
# High/low slope count

At fixed positive depth scale in pressure units. Image q is the simultaneous mask.
The conclusion about the image of the *whole* ordinary library bounds all delays
back in the shallow screen. Abstractly, this is amplification through two floors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PointCount

variable {α β : Type*} [Lattice α] [Ranked α] [OrderBot α] [Lowers α]
  [Lattice β] [Ranked β] [OrderBot β] [Lowers β]

structure Pref (p : ℝ → α → α) : Prop where
  mono (t : ℝ) : Monotone (p t)
  small (t : ℝ) (x : α) : p t x ≤ x
  kills (t : ℝ) (x : α) : lower t (p t x) = ⊥
  clips (t : ℝ) (x : α) : gap (p t x) ⊥ = clip x ⊥ t
  boosts {h s : ℝ} {x y : α} (hs : 0 ≤ s) (hh : 0 ≤ h)
    (k : lower h x = ⊥) (l : x ≤ lower s y) : x ≤ lower s (p (s+h) y)

structure Image (q : α → β) : Prop where
  bot : q ⊥ = ⊥
  drop (t : ℝ) (x : α) : q (lower t x) = lower t (q x)
  sup (x y : α) : q (x ⊔ y) = q x ⊔ q y
  gap_le (x y : α) : gap (q x) (q y) ≤ gap x y

variable {p : ℝ → α → α} {q : α → β}
variable {x y z a : α} {h b H A r : ℝ}

theorem Image.mono (Q : Image q) : Monotone q := fun x y h => by
  rw [← sup_eq_right, ← Q.sup, sup_eq_right.mpr h]

theorem Image.kills (Q : Image q) (hx : lower h x = ⊥) : lower h (q x) = ⊥ := by
  rw [← Q.drop, hx, Q.bot]

theorem Image.clip_loss (Q : Image q) (P : Pref p) (h : ℝ) (l : x ≤ y) :
    clip x ⊥ h - clip (q x) ⊥ h ≤ clip y ⊥ h - gap (q (p h y)) ⊥ := by
  have i := clip_mono_left (Q.mono (P.small h x)) ⊥ h
  rw [clip, Q.kills (P.kills ..), gap_self, sub_zero] at i
  rw [← P.clips, ← P.clips]
  have j := Q.gap_le (p h y) (p h x)
  rw [gap, gap, inf_eq_right.mpr (Q.mono (P.mono h l)), inf_eq_right.mpr (P.mono h l)] at j
  simp only [gap, inf_bot_eq] at i ⊢
  linarith

private theorem sec (hh : 0 < h) (hb : 0 < b) (x : α) :
    b * clip (lower b x) ⊥ h ≤ clip x ⊥ b * h := by
  have i := (concaveOn_clip x ⊥).slope_anti_adjacent (x:=0) (y:=b) (z:=h+b)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) hb (by linarith)
  rw [add_sub_cancel_right, clip_zero, sub_zero, sub_zero, div_le_div_iff₀ hh hb,
    mul_comm _ b, clip, lower_add hh.le hb.le, clip, sub_sub_sub_cancel_left] at i
  exact i

/-- Earlier increments at least as big. -/
theorem grow (hh : 0 < h) (hb : 0 < b) (i : h*r ≤ clip (lower b x) ⊥ h) :
    b*r ≤ clip x ⊥ b :=
  le_of_mul_le_mul_right (by
    refine le_trans ?_ (sec hh hb x)
    rw [mul_assoc, mul_comm r h]
    exact mul_le_mul_of_nonneg_left i hb.le) hh

theorem shrink (hh : 0 < h) (hl : h ≤ b) (i : b*r ≤ clip x ⊥ b) :
    h*r ≤ clip x ⊥ h := by
  rcases hl.eq_or_lt with rfl|l
  · exact i
  · have t := sec (sub_pos.mpr l) hh x
    rw [clip, ← lower_add (by linarith) hh.le, sub_add_cancel] at t
    unfold clip at t i ⊢
    apply le_of_mul_le_mul_right _ (hh.trans l)
    nlinarith only [t, mul_le_mul_of_nonneg_left i hh.le]

/-- A distant coupon allowing a floor loss. -/
theorem shallow (hh : 0 < h) (hl : h ≤ A) (u : 0 ≤ H)
    (i : A*r + clip x ⊥ H ≤ clip x ⊥ A) :
    h*r ≤ clip (lower H x) ⊥ h := by
  apply shrink hh hl
  have j := i.trans (clip_mono x ⊥ (show A ≤ A+H by linarith))
  unfold clip at j ⊢
  rw [lower_add (by linarith) u] at j
  linarith

/-- The kernel loss in a larger simultaneous window is controlled by native coupons. -/
theorem Image.amplify (Q : Image q) (P : Pref p) {δ : ℝ} (hd : 0 < δ)
    (hb : 0 ≤ b) (hh : b < h)
    (kn : lower b z = ⊥)
    (inc : z ≤ lower h y)
    (n : δ*r ≤ clip (q z) ⊥ δ) :
    (h-b)*r ≤ gap (q (p h y)) ⊥ := by
  have j := Q.mono (P.boosts (show 0 ≤ h-b by linarith) hb kn
    (inc.trans (lower_anti (by linarith) _)))
  rw [Q.drop, sub_add_cancel] at j
  exact (grow hd (by linarith) (n.trans (clip_mono_left j _ _))).trans (clip_le ..)

/-- High offers raised first in presence of low bids, the latter's gain separated
by the height of the high coupons. -/
theorem joined (h : ℝ) (x : α) (k : lower H a = ⊥) :
    clip a x h + clip (lower H x) ⊥ h ≤ clip (a ⊔ x) ⊥ h := by
  have comm : lower H (lower h x) = lower h (lower H x) := by
    rcases le_total H 0 with u|u
    · simp [lower_nonpos u]
    rcases le_total h 0 with v|v
    · simp [lower_nonpos v]
    rw [← lower_add u v, add_comm, lower_add v u]
  rw [clip_eq_gap, clip_eq_gap, clip_eq_gap, sup_bot_eq, sup_bot_eq, lower_sup]
  have w : lower H (lower h a) = ⊥ :=
    le_bot_iff.mp ((lower_mono _ (lower_le ..)).trans (le_of_eq k))
  have j := gap_lower_le H (lower h a ⊔ x) (lower h a ⊔ lower h x)
  rw [lower_sup, lower_sup, w, comm, bot_sup_eq, bot_sup_eq] at j
  refine (add_le_add le_rfl j).trans_eq ?_
  rw [gap_eq, gap_eq, gap_eq, ← sup_assoc, sup_eq_left.mpr (lower_le ..),
    sup_eq_left.mpr (sup_le_sup_left (lower_le ..) _),
    sup_eq_left.mpr (sup_le_sup (lower_le ..) (lower_le ..))]
  ring

/--
Sufficient conditions collecting all insertion bids for masked revenue `r`, via:

* `a` the high auction's result
* `x` low displacement
* `y` simultaneous native point ceiling
* `z` masked native auction input
* `A` low displacement large lowering test
* `H` floor
* `h` high small raise
* `δ` native small raise
* `b` native coupon cap

Rates in *absolute* units. `m`=ceiling native total. `L`=target low with
the floor loss already paid (`H/A` times ceiling bound). -/
def Revenue (q : α → β) (join : α) (h r : ℝ) : Prop :=
  ∃ a x y z : α, ∃ H A b δ m L K N : ℝ,
    join = a ⊔ x ∧ 0 ≤ H ∧ 0 < h ∧ h ≤ A ∧ 0 ≤ b ∧ b < h ∧ 0 < δ ∧
    x ≤ y ∧ z ≤ lower h y ∧
    lower H a = ⊥ ∧ lower b z = ⊥ ∧ TailLE y ⊥ m ∧
    A*L + H*m ≤ clip x ⊥ A ∧
    h*K ≤ clip (q a) (q x) h ∧
    δ*N ≤ clip (q z) ⊥ δ ∧
    h*(r - L - K + m) ≤ (h-b)*N

theorem Image.claim (Q : Image q) (P : Pref p) {J : α}
    (R : Revenue q J h r) : 0 < h ∧ h*r ≤ clip (q J) ⊥ h := by
  obtain ⟨a,x,y,z,H,A,b,δ,m,L,K,N,rfl,H0,h0,hA,b0,bh,d0,xy,zy,
    la,lz,c,low,high,nat,ineq⟩ := R
  have gain := Q.amplify P d0 b0 bh lz zy nat
  have loss := Q.clip_loss P h ((lower_le H x).trans xy)
  rw [Q.drop] at loss
  have pay : clip x ⊥ H ≤ H*m := by
    rcases H0.eq_or_lt with rfl|u
    · simp
    exact (clip_mono_left xy _ _).trans (c H u)
  have rate := shallow h0 hA H0 ((add_le_add le_rfl pay).trans low)
  rw [Q.sup]
  refine ⟨h0,le_trans ?_ (joined _ _ (Q.kills la))⟩
  linarith only [gain, loss, rate, high, ineq, c h h0]

/-- Using coupons at arbitrarily small scale inside a fixed prefix,
the measured image length is as high as predicted. Take the prefix through
the arithmetic ordinary carrier. -/
theorem screen_bound (u : β) {d r : ℝ} (hd : 0 < d)
    (F : ∀ b ∈ Set.Ioo 0 d, ∃ h : ℝ, ∃ j : β,
      j ≤ lower (d-b) u ∧ 0 < h ∧ h*r ≤ clip j ⊥ h) :
    d*r ≤ gap u ⊥ := by
  by_contra! g
  obtain ⟨b,hb,hi⟩ := exists_between hd
  have t (b : ℝ) (hb : 0 < b) (hi : b < d) : (d-b)*r ≤ gap u ⊥ := by
    obtain ⟨h,j,l,p,v⟩ := F b ⟨hb,hi⟩
    exact (grow p (by linarith) (v.trans (clip_mono_left l _ _))).trans (clip_le ..)
  have hp : 0 < r := pos_of_mul_pos_right ((gap_nonneg ..).trans_lt g) hd.le
  obtain ⟨c,hc,hl⟩ := exists_between (div_pos (sub_pos.mpr g) hp)
  have e := t _ (lt_min hb hc) ((min_le_left b c).trans_lt hi)
  have l := (lt_div_iff₀ hp).mp ((min_le_right b c).trans_lt hl)
  linarith
