module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Forge

/-!
# Localizing one coupon per knot

Use the challenger encoding just the tied chunks. As an extra selector
(to allow even dimension zero), ask that the votes of the *paid* chunks
win to small error. Where the discount is needed this selector cannot
fade continuously; thus it allows the discount to switch on and off.

No positivity of the fee prices or dimension necessary; works when a cap
is clipping the apex too. We don't put the cap in the selector.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Insertion

variable {J C : Type*} [Fintype J] [LinearOrder J] [LinearOrder C] [Fintype C] [Nonempty C]
  {d : ℕ} {κ τ : ℝ}

namespace Insertion.Knot

def selector (k : Knot J C d) (G : Grid J C) (κ : ℝ) : ℝ :=
  max 0 (2 * κ - ∑ j ∈ k.paid, (G.cost j (k.vote j) - G.bid j))

variable {k : Knot J C d} {G : Grid J C}

lemma selector_wins (hτ : 0 ≤ τ) (e : k.colors = G.close τ) :
    2 * κ ≤ k.selector G κ := by
  apply le_trans _ (le_max_right ..)
  rw [Finset.sum_eq_zero fun j hj => sub_eq_zero.mpr (vote_wins hτ e hj), sub_zero]

lemma lock (h : G.Regular d τ) (hs : 2 * κ * (d + 1) ≤ τ)
    (hpen : G.penalty k.colors ≤ 2 * κ)
    (hsel : 0 < k.selector G κ) : k.colors = G.close τ := by
  rcases Nat.eq_zero_or_pos d with hd|hd
  swap
  · apply h.detect hd k.chamber
    exact le_trans (mul_le_mul_of_nonneg_right hpen (by positivity)) hs
  subst d
  simp only [Nat.cast_zero, zero_add, mul_one] at hs
  have hemp : k.keep = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp k.card_keep_le)

  funext j
  have hj : j ∈ k.paid := by simp [paid, hemp]
  have hv : k.vote j ∈ k.colors j := (k.chamber.nonempty j).choose_spec
  have hv' : k.vote j ∈ G.close τ j := by
    rw [Grid.mem_close, add_comm, ← sub_le_iff_le_add]
    apply le_trans _ hs
    rw [selector, lt_max_iff, or_iff_right (lt_irrefl _), sub_pos] at hsel
    exact le_trans (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (G.bid_le i _)) hj) hsel.le
  apply Finset.Subset.antisymm
  · intro x hx
    have := (Finset.card_le_one_iff.mp k.chamber.card_le)
      ((mem_colors _).mpr ⟨_, hx⟩) ((mem_colors _).mpr ⟨_, hv⟩)
    exact this.symm ▸ hv'
  · intro x hx
    have := (Finset.card_le_one_iff.mp h.card_le)
      ((mem_colors _).mpr ⟨_, hx⟩) ((mem_colors _).mpr ⟨_, hv'⟩)
    exact this.symm ▸ hv

end Insertion.Knot

namespace Wall.Forge

variable {Z : Type*}

def snip (F : Forge Z J C) (κ : ℝ) (k : Knot J C d) (ped cap : Z → ℝ) : F.Coupon where
  collect := {k.colors}
  keep := k.keep
  κ := κ
  pedestal := ped
  gate z := k.selector (F.grid z) κ
  apex := cap ⊓ (ped + ∑ j ∈ k.keep, F.bid j)

variable {F : Forge Z J C} {z : Z}

omit [LinearOrder J] [LinearOrder C] in
lemma Coupon.offer_lower (c : F.Coupon) (z : Z) (t : ℝ) :
    min (c.apex z) (c.raw z - t) ≤ c.offer t z := by
  rcases lt_or_ge (c.offer t z) (c.apex z) with h|h
  · obtain ⟨_, A, _, e⟩ := Coupon.offer_lt h
    rw [e]
    exact (min_le_right ..).trans <|
      sub_le_sub_right (le_add_of_nonneg_right ((F.grid z).penalty_nonneg A)) t
  · exact (min_le_left ..).trans h

omit [LinearOrder J] [LinearOrder C] in
lemma Coupon.active_high {c : F.Coupon} (hκ : 0 ≤ c.κ) (h : ¬ (c.site z).Flat) :
    c.raw z - 2 * c.κ < c.apex z := by
  contrapose! h
  have e (t : ℝ) (ht : t ≤ 2 * c.κ) : c.apex z = c.offer t z :=
    le_antisymm ((le_min le_rfl (le_trans h (sub_le_sub_left ht _))).trans (c.offer_lower z t))
      (c.offer_le t z)
  exact ⟨e _ (by linarith), e _ le_rfl⟩

variable {ped cap : Z → ℝ} {k : Knot J C d}

lemma snip_fair (hκ : 0 ≤ κ) : (F.snip κ k ped cap).Fair where
  nonneg := hκ
  cap := inf_le_right
  no_ties {A} hA := by
    have := Finset.mem_singleton.mp hA
    subst A
    exact k.tied_keep

lemma snip_eligible (hκ : 0 < κ) (e : k.colors = (F.grid z).close 0)
    (h : (F.snip κ k ped cap).raw z ≤ cap z) :
    (F.snip κ k ped cap).Eligible z :=
  ⟨Finset.mem_singleton.mpr e.symm, min_eq_right h,
    lt_of_lt_of_le (by positivity) (k.selector_wins le_rfl e)⟩

lemma snip_active (hκ : 0 ≤ κ) (hs : 2 * κ * (d + 1) ≤ τ)
    (hr : (F.grid z).Regular d τ)
    (ha : ¬ ((F.snip κ k ped cap).site z).Flat) :
    k.colors = (F.grid z).close τ ∧ (F.snip κ k ped cap).raw z - 2 * κ < cap z := by
  obtain ⟨hg, A, hA, hp⟩ := (snip_fair hκ).active ha
  have := Finset.mem_singleton.mp hA
  subst A
  exact ⟨Knot.lock hr hs hp.le hg, (Coupon.active_high hκ ha).trans_le (min_le_left ..)⟩

lemma snip_bounds (hκ : 0 ≤ κ) (hc : 0 ≤ cap z)
    (h : 2 * κ ≤ (F.snip κ k ped cap).raw z) :
    (F.snip κ k ped cap).apex z ∈ Set.Icc 0 (cap z) ∧
    (F.snip κ k ped cap).tip.shallow z ∈ Set.Icc 0 (cap z) ∧
    (F.snip κ k ped cap).tip.deep z ∈ Set.Icc 0 (cap z) := by
  let c := F.snip κ k ped cap
  have ha : c.apex z ∈ Set.Icc 0 (cap z) :=
    ⟨le_min hc (le_trans (by positivity) h), min_le_left ..⟩
  have hh (t : ℝ) (ht : t ≤ 2 * κ) : c.offer t z ∈ Set.Icc 0 (cap z) :=
    ⟨(le_min ha.1 (sub_nonneg.mpr (ht.trans h))).trans (c.offer_lower _ _),
      (c.offer_le _ _).trans ha.2⟩
  exact ⟨ha, hh κ (by linarith), hh _ le_rfl⟩

variable {R : Roster} {S : Shape R} {D : Till S Z} {L : J → D.Horizon} {M : D.Horizon}

lemma snip_good (h : D.Good) (g : F.Good D L τ)
    (hκ : 0 ≤ κ) (hk : Till.Cash κ) (hs : 2 * κ * (d + 1) ≤ τ)
    (hr : ∀ z, (F.grid z).Regular d τ)
    (hp : D.Gold (M - ∑ j ∈ k.keep, L j) ped) (hc : D.Gold M cap) :
    (F.snip κ k ped cap).Good D L M := by
  have he : (F.snip κ k ped cap).Fair := snip_fair hκ

  refine Coupon.Budget.good {
    toFair := he
    cash := hk
    ped := hp
    apex := hc.inf ((F.snip κ k ped cap).raw_gold g h hp) h
    toll := ?_
    gate := fun _ => le_max_left ..
    room := ?_
  } g ?_
  · have e : (F.snip κ k ped cap).gate =
        0 ⊔ ((fun _ => 2 * κ) - ∑ j ∈ k.paid, (F.cost j (k.vote j) - F.bid j)) := by
      ext z
      rw [Pi.sup_apply, Pi.sub_apply, Finset.sum_apply]
      rfl
    rw [e]
    have hc : Till.Cash (2 * κ) := by rw [two_mul]; exact hk.add hk
    exact Till.paid_zero.sup ((h.paid_const hc).sub <| Till.paid_sum fun j _ =>
      (g.etch j _).paid.sub (g.bid h j).paid) h
  · intro A z hA ha hz
    have := Finset.mem_singleton.mp hA
    subst A
    exact Knot.selector_wins g.nonneg (Knot.lock (hr z) hs (he.deficit ha).le hz)
  · intro A hA j _
    have := Finset.mem_singleton.mp hA
    subst A
    apply le_trans _ hs
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs : k.colors j ⊆ colors k.colors := fun _ hi => (mem_colors _).mpr ⟨_, hi⟩
    exact_mod_cast (Finset.card_le_card hs).trans k.chamber.card_le

end Wall.Forge
end OAI.NumberTheory.Langlands.LatticeModifications
