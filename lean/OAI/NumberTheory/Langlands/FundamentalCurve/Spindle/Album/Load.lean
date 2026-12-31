module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LoadAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Hall
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Placard.Thumb
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album.Tune

/-!
# Loading the album

Each joint notepad state is a normalized reading of one raw grade, hence
has a coupon. Entanglement release targets exactly a closed convex hull of
such states; no regularity, consistency across raw scenarios, or bounds on
card or matrix dimensions are needed to join release to stopping.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album

open scoped Ac Matrix.Norms.Elementwise
open Var Mirror Entangle Matrix

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} [Measured C] [LengthComplete C]
variable {σ ι : Type} [Fintype σ] [Fintype ι] {X : σ → C}

variable {b : Album S} {P : Placard X ι}

local notation "κ" => (![M.a⁻¹,1] : Fin 2 → ℝ)

lemma PlaysFor.coupon
    (h : b.PlaysFor P)
    (hpos : 0 < len C (bipro X))
    (hr : P.Regular κ)
    {n} (F : FlagChain (Sb (bipro X)) n)
    (hg : P.chart.Good F)
    (D : Fin 2 → Matrix ι (Fin 2) ℝ) (hb : RationalEntries (D 1))
    (hz : ∀ i, 0 < len C (X i) → ∀ x, P.slope i (probe 1 (D 1 *ᵥ x)) = 0) :
    P.thumb κ F D ∈ coupons b := by
  obtain ⟨s, e, slot, q, k⟩ := h hpos
  let l := Sleeve.mk s n F
  obtain ⟨p, shift, ht⟩ := exists_tuned slot q (D 0)
  choose t he using fun i => exists_diag_probe (P.chart.θ F i) (D 1) 1
  obtain ⟨tok, hf, hj⟩ := k.ride (D 1) hb hz

  have chain (a c x y) (u v : Fin n → ℝ)
      (hu : ∀ i, F.mass i ≠ 0 → P.chart.θ F i (probe a (D a *ᵥ x)) = u i)
      (hv : ∀ i, F.mass i ≠ 0 → P.chart.θ F i (probe c (D c *ᵥ y)) = v i) :
      (P.thumb κ F D).g (probe a x) (probe c y) =
        ∑ i, l.prob i * (u i * v i) := by
    rw [Placard.thumb_g, Chart.g_apply, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [Sleeve.prob, l]
    by_cases hi : F.mass i = 0
    · simp [hi]
    rw [hu i hi, hv i hi]
    ring

  refine ⟨_, l, p, shift, tok, t, variance P F (D 1), {
    valid := k.sleeve F hg
    rides := hj F hg t he
    fallback := hf
    gAA := fun x y => chain 0 0 x y _ _
      (fun i hi => k.theta ht hg i hi x)
      (fun i hi => k.theta ht hg i hi y)
    gAB := fun x y => chain 0 1 x y _ _
      (fun i hi => k.theta ht hg i hi x)
      (fun i _ => (he i y).symm)
    gBB := fun x y => chain 1 1 x y _ _
      (fun i _ => (he i x).symm)
      (fun i _ => (he i y).symm)
    correct := P.thumb_correct κ F D hr hg
    eAA := fun x y => ?_
    eBB := P.thumb_e_zero κ F D hr hz
    wA := fun x => ?_
    wB := fun x => le_of_eq (P.thumb_r κ F D 1 x).symm
  }⟩
  · rw [aFee, aFee, Placard.thumb_e_same _ _ _ _ hr,
      ← e.sum_comp, Finset.sum_div, Sleeve.sectorCost]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [k.mixSlope ht, k.slope ht, k.slope ht, ← k.weight, mul_div_right_comm]
    rfl
  · rw [aFee, Placard.thumb_w, mul_div_cancel₀ _ hpos.ne', k.energyEq ht hg]

lemma load [EntangleAPI] (h : AlignCal.Seeds κ b.PlaysFor) : b.Loaded := by
  obtain ⟨K, hK, hc⟩ := h
  have key (N₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ n ≥ N₀, ∃ R : RawBase C,
        R.Raw κ K n ε ∧ RationalEntries (R.wire 1) ∧ R.Tickets κ (coupons b) := by
    obtain ⟨n, hn, R, hr, hp, hw⟩ := hc ε hε N₀
    exact ⟨n, hn, R, hr, hw, fun F => hp.coupon hr.pos hr.regular F⟩
  obtain ⟨s, hs, -, -, hr⟩ := release_hall (by rfl) hK key zero_le_one
  exact ⟨s, 1, zero_lt_one, {
    cross := hr.gAB
    bAA := hr.b_in 0
    bBB := hr.b_in 1 a0 a1
    a := hr.flat 0
    b := hr.flat 1
  }, hs⟩

public theorem loader [EntangleAPI] : LoadAPI where
  loaded _ := load

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album
