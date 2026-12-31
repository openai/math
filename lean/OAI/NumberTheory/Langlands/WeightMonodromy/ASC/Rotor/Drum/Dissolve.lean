module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Hoop
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Liquid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.StampLoss

/-! Isolating a strand in the local slot loss. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding _root_.MeasureTheory

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  {v : R.Place} {s : Specialization v} {len : R.C → ℝ}
  {d : Drum R K} {k : K.G → ℝ}

/-- Common loss coefficient of the sensor kernel. -/
def dye (d : Drum R K) (k : K.G → ℝ) := d.I.moment * (∑ g, k g) / 2

omit [Ambient R] in
theorem dye_nonneg (hk : GraphKernel k) : 0 ≤ d.dye k :=
  div_nonneg (mul_nonneg d.I.moment_pos.le (Finset.sum_nonneg fun _ _ => hk.nonneg _))
    (by norm_num)

variable (hs : StampLoss s len d.bundle 1 d.w d.slot d.I k)

include hs

section
omit [Ambient R]

private theorem dye_apply {a} (ha : ∀ g, a g ∈ Set.Icc 0 d.w) :
    s.lossAt len d.bundle (same d.bundle d.slot d.I a) =
      d.I.moment / Nat.card K.G * graphQuad k a := by
  have hc := hs.formula (a := a) (fun g => (ha g).1) ((Profile.mass_le_mass
    (coat_le_coat le_rfl (fun g => (ha g).2))).trans d.fits)
  rwa [one_mul] at hc

theorem dye_scalar : d.Scalar (s.lossAt len) (d.dye k) := by
  intro t ht
  rw [dye_apply hs (fun _ => ht), graphQuad_const, dye]
  have : (Nat.card K.G : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := K.G)).ne'
  field_simp

private theorem dye_isolated {a} (ha : ∀ g, a g ∈ Set.Icc 0 d.w)
    {t} (ht : t ∈ Set.Icc 0 d.w) {i} (he : ∀ g, g ≠ i → a g = t) :
    s.lossAt len d.bundle (same d.bundle d.slot d.I a) =
      (d.dye k * t ^ 2 - 2 * d.dye k / Nat.card K.G * t ^ 2) +
      2 * d.dye k / Nat.card K.G * t * a i := by
  have eqn := hs.toGraphKernel.quad_change (a := fun _ => t) (fun _ h => (he _ h).symm)
  rw [graphRow_const] at eqn
  rw [dye_apply hs ha, ← dye_scalar hs t ht, dye_apply hs (fun _ => ht),
    sub_eq_iff_eq_add.mp eqn, dye]
  ring

end
variable (h : M.Valid) {A : Alphabet}

omit hs in
private theorem dye_expect (hL : d.Hoop s len M A)
    {x : K.G → S.Flag A} (hx : d.Fits x)
    {y} (hy : y ∈ Ages (S.Cut A) d.w) (f : ℝ → K.G → ℝ)
    (hf : ∀ i, (x i = y ∧ (fun t => f t i) = id) ∨
      ∃ b, x i = .constant b ∧ (fun t => f t i) = fun _ => b)
    {p : ℝ → ℝ} (hp : ∀ t ∈ Set.Icc 0 d.w,
      s.lossAt len d.bundle (same d.bundle d.slot d.I (f t)) = p t) :
    d.leak h (s.lossAt len) x = ∫ t, p t ∂y.law := by
  obtain ⟨_, frame⟩ := hL
  have grid := (clear_send h y).grid (M.r.neutral _)
  have realizes i : (send h y).grid.Realizes (send h (x i)).toScore (fun t => f t i) := by
    rcases hf i with ⟨e, e'⟩ | ⟨b, e, e'⟩
    · rw [e, e']
      exact Score.realizes _
    · rw [e, e',send_const]
      exact Grid.realizes_constant ..
  refine (frame.loss_read grid (f := f) realizes (fun i => (hx.send h i).2)).trans ?_
  rw [Score.law_grid, law_send]
  exact integral_congr_ae (((y.realizes.inRange_iff _ _).mp hy).mono hp)


private theorem dye_one (hL : d.Hoop s len M A)
    {x : K.G → S.Flag A} (hx : d.Fits x) {t} (ht : t ∈ Set.Icc 0 d.w) (i)
    (he : ∀ g, g ≠ i → x g = .constant t) :
    d.leak h (s.lossAt len) x =
      rk (⊤ : S.Cut A) * (d.dye k * t ^ 2 - 2 * d.dye k / Nat.card K.G * t ^ 2) +
      2 * d.dye k / Nat.card K.G * t * (x i).mean := by
  classical
  have integ : Integrable (fun y => y) (x i).law := (x i).l2.l1
  rw [Score.mean, ← integral_const_mul, ← (x i).law_real_univ,
    ← smul_eq_mul, ← integral_const, ← integral_add (integrable_const _) (integ.const_mul _)]
  let f (y : ℝ) (g : K.G) := if g = i then y else t
  refine dye_expect h hL hx (hx i) f (fun g => ?_) ?_
  · by_cases eqn : g = i
    · subst g
      left
      exact ⟨rfl, funext fun y => by simp [f]⟩
    · exact .inr ⟨t, he g eqn, by simp [f, eqn]⟩
  intro y hy
  have hc g : f y g ∈ Set.Icc 0 d.w := by unfold f; split <;> assumption
  rw [dye_isolated hs hc ht (i := i) (by simp +contextual [f])]
  simp [f]

theorem dye_melt (hL : d.Hoop s len M A) :
    Melt d.w (d.dye k) (d.leak (A := A) h (s.lossAt len)) where
  cap := d.pos.le
  rate := dye_nonneg hs.toGraphKernel
  same hx := by
    rw [Score.pair_self_eq_integral, ← integral_const_mul]
    exact dye_expect h hL (fun _ => hx) hx (fun t _ => t)
      (fun _ => .inl ⟨rfl, rfl⟩) (dye_scalar hs)
  amid hx hy _ ht i tx ty := by
    rw [dye_one hs h hL hx ht i tx, dye_one hs h hL hy ht i ty]
    ring

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
