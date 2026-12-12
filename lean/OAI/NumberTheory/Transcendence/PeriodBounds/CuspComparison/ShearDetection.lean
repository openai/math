module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseGauge
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoordinateTest

/-! # Pulling back a test and detecting a small shear
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

namespace Meter.Laws

variable {A : Arena} [Fold A] [Arena.Laws]
    {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (h : Laws m k toll)
include h
variable {X Y Q R : Type} [Alphabet Q]

lemma pull {l u : ℝ} (hl : l ≤ u) {a : A X} {b : A Y} (ha : Lower l a) (hb : Lower l b)
    (z : Y → ℂ) (p : X → ℂ)
    (e : Equiv.Perm (X × Y)) [Finite R] (f : X × Y → R) (v : R → ℂ)
    (eqn : ∀ x, z (e x).2 = z x.2 + p x.1 + v (f x))
    {d g : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g) (hv : ∀ r, ‖v r‖ ≤ g)
    {w : Q → ℂ} (sw : EvenList w) (hw : ∀ q, ‖w q‖ ≤ d) :
    m.fee u a (tone p w) ≤
      2 * m.fee u b (tone z w) + 2 * dist (run e (a ⊠ b)) (a ⊠ b) +
        (4 * (g * d) + 2 * (u-l) * √(width R)) := by
  let x := a ⊠ b
  have := A.alphabet x
  rw [← h.toneLeft u a b]
  let q (x : X × Y) := z x.2
  apply (h.sub_tone _ _ (q ∘ e) _ _).trans
  rw [← h.toneRun]
  rw [show q ∘ e - (fun x => p x.1) = q + v ∘ f by
    funext y; simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, q, eqn]; ring]
  apply (add_le_add (h.lip _ _ (a ⊠ b) _) (h.toneAdd ..)).trans
  rw [show q = (fun x => z x.2) from rfl, h.toneRight]
  have er : m.fee u (a ⊠ b) (tone (v ∘ f) w) ≤
      4 * (g * d) + 2 * (u-l) * √(width R) := by
    apply (h.toneShift hl (ha.pack hb) hd hg sw hw (fun x => hv _) f
      (fun _ _ h => congrArg v h)).trans
    have h' := sub_nonneg.mpr hl
    gcongr
    exact shannon_le_target _
  linarith

abbrev Carry := Set.Icc (-5:ℤ) 5

def static (t : Therm) := 46 + 2 * t.width * √(width Carry)

variable (t : Therm)

/-- Finite-band shear detector. The right side is a multiple independent of
the band, radix and k, plus four times the shear displacement. -/
theorem detect {β F s : ℝ}
    (hβ : 0 ≤ β) (β1 : β < 1) (F0 : 0 ≤ F)
    (s0 : 0 < s) (s1 : s ≤ 1) (sF : -Real.log s ≤ F * k^β)
    (hk : 1 ≤ k)
    (big : (Digit.val:ℝ)^2 ≤ k^((1-β)/2)) :
    ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ (B : DigitBand Unit), Straddles B d →
    let X := Labels B
    let a := B.step A t 0
    ∀ b : A X, Lower t.l b →
    ∀ C : ℝ, (∀ (Q : Type) [Alphabet Q] (w : Q → ℂ), EvenList w →
      (∀ q, ‖w q‖ ≤ 2) → m.fee t.u b (tone (part ()) w) ≤ C) →
    ∀ (e : Equiv.Perm (X × X)) (g : X → ℂ), (∀ x, ‖g x‖ ≤ δ) →
    (∀ x, ∃ v : Carry,
      part () (e x).2 = part () x.2 + (s * part () x.1 +
        (Int.fract (s * coarse x.1 ()) + g x.1)) + (v : ℤ)) →
    t.width * √((1-β)/4) * √(Real.log k) ≤
      2 * (2 * C + static t + 8 + 32 * (3 + F)) +
      4 * dist (run e (a ⊠ b)) (a ⊠ b) := by
  obtain ⟨d, hd⟩ := h.hum t hβ β1 F0 s0 s1 sF hk big
  obtain ⟨δ,hδ,δ1⟩ := h.tame t.le 2 zero_lt_one
  refine ⟨d, δ, hδ, ?_⟩
  intro B hB
  dsimp only
  intro b hb C hC e g hg eqn
  let a := B.step A t 0
  let D := dist (run e (a ⊠ b)) (a ⊠ b)
  change _ ≤ _ + 4 * D
  refine (hd B hB (2 * C + static t + 2 * D) ?_).trans (by linarith)
  intro Q _ w sw hw
  choose f hf using eqn
  let r (x : Labels B) : ℂ := (Int.fract (s * coarse x ()) : ℝ)
  let p x := s * part () x + (r x + g x)
  have rd : a = reread A t.l t.u coarse := hB.zero.step ..
  have ha : Lower t.l a := by rw [rd]; exact lower_reread t.le _
  have pc := h.pull t.le ha hb (part ()) p e f (fun v => (v : ℤ)) hf
    (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 5)
    (fun v => by rw [Complex.norm_intCast]; exact_mod_cast abs_le.mpr v.2) sw hw
  apply (h.sub_tone _ a p _ _).trans
  rw [show p - (fun x => s * part () x) = r + g by funext; simp [p]]
  have er : m.fee t.u a (tone (r + g) w) ≤ 2 * (1 * 2) + 1 := by
    rw [rd]
    apply (h.toneAdd ..).trans
    apply add_le_add _ (δ1 coarse sw hw hg)
    refine (h.read_hot t.le _ _ ?_).trans (gauge_uniform (by norm_num) (by norm_num) ?_ hw)
    · intro x y h
      funext i; simp [tone, r, h]
    · intro x
      rw [show r x = Int.fract (s * coarse x ()) from rfl,
        Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
  unfold D static Therm.width
  linarith [hC _ w sw hw]

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
