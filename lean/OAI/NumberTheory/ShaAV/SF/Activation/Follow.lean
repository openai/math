module

public import OAI.NumberTheory.ShaAV.SF.Activation.Shift
public import OAI.NumberTheory.ShaAV.SF.Activation.Quiet
public import OAI.NumberTheory.ShaAV.SF.Activation.Interface

/- Modified from ShaFiniteness.Activation.Follow; see also credits in ShaFiniteness. -/

/-!
# Following the target

Combine the pointwise shift approximation with quietness for
the reading-dependent ripple. The small error exceptional set
budget survives conditioning on our event.
-/

@[expose] public section
noncomputable section

open scoped BigOperators
namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

private lemma conditional {ι : Type*} [Fintype ι] {e : Finset ι} {f : ι → ℝ} {k b : ℝ}
    (he : e.Nonempty) (hf : ∀ i, 0 ≤ f i) (hb : 0 ≤ b) (h : (𝔼 i, f i) ≤ b)
    (w : (Nat.card ι : ℝ) ≤ e.card * k) :
    (𝔼 i ∈ e, f i) ≤ k * b := by
  haveI : Nonempty ι := ⟨he.choose⟩
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ (by positivity),
    ← Nat.card_eq_fintype_card] at h
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left w hb
    _ = _ := by ring

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

variable {c w N} {J : ArchKitV d.arena} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}
local notation "iris" => Board.Eye.iris (c.day m)

namespace Primer

variable [PriceTheory] {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h
local notation "Yc" => clip Y (-C0) C0

private lemma follow (fine : u.P ^ (100*A) ≤ N) (spec : SpecsV w J c.l s T)
    {ev sh} (hit : s.Realizes ev sh c.tag) (hm : m ∈ ev) {r : ℝ}
    (quiet : ∀ a, dist (iris (c.P.route (c.ripple m a) Y)) (iris Y) ^ 2 ≤ r) :
    dist (iris (c.printFlag N T Z)) (iris (c.targetFlag (sh m) (c.baseFlag N Z))) ^ 2 ≤
      2 * (8 * c.mist) ^ 2 + 2 * r := by
  obtain ⟨g,a,safe,gate,bound⟩ := h.shift fine spec hit hm
  rw [targetFlag, baseFlag, ← c.P.route_mul, gate]
  let b := c.ripple m a
  let δ := dist (iris (c.P.route b Y)) (iris Y)
  have err : dist (iris (c.P.route g Yc)) (iris (c.P.route (g*b) Yc)) ≤ δ := by
    rw [c.P.route_mul, (c.day m).iris_route safe, (c.day m).iris_route safe, dist_warp, dist_comm]
    have push (x : c.Flag) : iris (clip x (-C0) C0) = clip (iris x) (-C0) C0 :=
      (c.day m).grade.toPush.push_clip ..
    rw [c.P.route_clip, push, push]
    exact dist_clip_le ..
  have back : dist (iris (c.P.route (g*b) Yc)) (iris (c.P.route (g*b) (c.work N Z))) ≤
      c.mist := by
    apply iris_small
    rw [c.P.dist_route]
    exact h.close_work
  calc
    _ ≤ (7*c.mist + δ + c.mist)^2 := by
      apply pow_le_pow_left₀ dist_nonneg
      exact (dist_triangle4 ..).trans (add_le_add (add_le_add bound err) back)
    _ ≤ 2 * (8 * c.mist) ^ 2 + 2 * δ^2 := by linarith only [sq_nonneg (8*c.mist - δ)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (quiet a) zero_le_two)

/-- On any realized shift, the printed flag tracks that shift of the base
flag through charge, on the full bar. -/
lemma tracks (fine : u.P ^ (100*A) ≤ N) (spec : SpecsV w J c.l s T) (quiet : c.Quiet Y) :
    c.Tracks (c.baseFlag N Z) s (c.printFlag N T Z) := by
  intro ev sh hit
  rcases ev.eq_empty_or_nonempty with rfl|he
  · rw [Finset.expect_empty]; money
  obtain ⟨ε,p,av,bd⟩ := quiet
  calc
    _ ≤ 𝔼 m ∈ ev, (2 * (8*c.mist)^2 + 2 * (scale c.q * u.P / u.L ^ (0.1:ℝ) + ε m)) :=
      Finset.expect_le_expect fun m hm => h.follow fine spec hit hm (bd m)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const he, ← Finset.mul_expect,
        Finset.expect_add_distrib, Finset.expect_const he]
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (conditional he p (by money) av hit.mass)) zero_le_two)).trans ?_
      money only

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
