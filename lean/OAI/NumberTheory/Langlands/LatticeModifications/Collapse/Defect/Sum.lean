module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect.Layer
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Tail

/-!
# Sum of the layer estimates

For summing the exterior layers (whose widened intervals overlap), use
an allowance consisting of *two* nearby tails. Each step uses at most
what drops off this allowance.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect

open CategoryTheory Limits
open scoped ZeroObject

variable {D : TriCat.{0}} {p : Price D} {r : D → ℂ} {K : ℝ}

variable {H H' M : D} {h : H ⟶ H'} {b : ℝ} {w : ℂ}

private lemma empty_buffer {S T : D} (j : S ⟶ M) (k : M ⟶ T) :
    Buffer p b j k (p.mass M) := by
  refine ⟨⟨0, 0, p.high_zero _ (isZero_zero _), ?_⟩, 0, 0, p.low_zero _ (isZero_zero _), ?_⟩
  · rw [zero_comp, p.cost_eq (D.id₂ M)]
  · rw [comp_zero, p.cost_eq' (D.id₁ M)]

private lemma Layer.piece (layer : Layer p r h b w) (m : Measured p r K)
    (j : H ⟶ M) (k : M ⟶ H') (e : j ≫ k = h) :
    ‖w‖ ≤ 121 * K * p.mass (p.piece (b - 0.18) (b + 0.18) M) := by
  obtain ⟨S,T,_,_,B,s,_,_,t,_,_,_,_,hs,lt,_,_,fg,part,rfl⟩ := layer
  let N := p.piece (b - 0.18) (b + 0.18) M
  have c := p.cut (b - 0.18) M
  have d := p.cut_upper (show b - 0.18 ≤ b + 0.18 by linarith) M
  obtain ⟨u, _, cu⟩ := c.ext
  obtain ⟨_, v, dv⟩ := d.ext
  obtain ⟨f, hf⟩ := p.lift cu c.low hs (s ≫ j)
  obtain ⟨g, hg⟩ := p.desc dv d.high lt (u ≫ k ≫ t)
  have eq : s ≫ h ≫ t = (f ≫ v) ≫ g := by
    rw [Category.assoc f, hg, ← Category.assoc f, hf, Category.assoc, ← Category.assoc j, e]
  have bound := square m hs lt (fg.trans eq) part (empty_buffer _ _)
  change ‖r B - r N‖ ≤ 120 * K * p.mass N at bound
  change ‖r B‖ ≤ 121 * K * p.mass N
  linarith [m.bound N, norm_sub_norm_le (r B) (r N)]

private lemma telescope (q : ℝ → ℂ) (z : ℂ) (F : ℝ → ℝ)
    (nn : ∀ x, 0 ≤ F x)
    (step : ∀ x, ‖q x - q (x + 0.32)‖ ≤ F x - F (x + 0.32))
    (eventually : ∃ a, ∀ x, a ≤ x → q x = z) (x) : ‖q x - z‖ ≤ F x := by
  obtain ⟨a, ha⟩ := eventually
  obtain ⟨n, hn⟩ := exists_nat_gt ((a - x) / 0.32)
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<0.32)] at hn
  induction n generalizing x with
  | zero =>
    rw [ha x (by push_cast at hn; linarith), sub_self, norm_zero]
    exact nn x
  | succ n ih =>
    specialize ih (x + 0.32) (by push_cast at hn; linarith)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q (x + 0.32)) _).trans (by linarith [step x])

variable {q : ℝ → ℂ} {z : ℂ}

private noncomputable def tail (p : Price D) (M : D) (x : ℝ) :=
  p.mass (p.lower (x - 0.02) M) + p.mass (p.lower (x + 0.02) M)

private lemma Account.step (a : Account p r h q z) (m : Measured p r K)
    (j : H ⟶ M) (k : M ⟶ H') (e : j ≫ k = h)
    (x y : ℝ) (hy : y = x + 0.32) :
    ‖q x - q y‖ ≤ 121 * K * (tail p M y - tail p M x) := by
  have t := (a.layer (x + 0.16)).piece m j k e
  rw [add_sub_cancel_right, show x + 0.16 + 0.16 = y by linarith,
      p.mass_piece (by linarith), show x + 0.16 + 0.18 = y + 0.02 by linarith,
      show x + 0.16 - 0.18 = x - 0.02 by linarith] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (by have := m.nonneg; positivity))
  unfold tail
  linarith [p.monotone_mass_lower M (show x + 0.02 ≤ y - 0.02 by linarith)]

private lemma exterior (a : Account p r h q z) (m : Measured p r K)
    (j : H ⟶ M) (k : M ⟶ H') (e : j ≫ k = h) (x) :
    ‖z - q x‖ ≤ 121 * K * tail p M x ∧
      ‖q x‖ ≤ 121 * K * (2 * p.mass M - tail p M x) := by
  have nn : 0 ≤ 121 * K := by have := m.nonneg; positivity
  constructor
  · have t := telescope (fun y => q (-y)) z (fun y => 121 * K * tail p M (-y))
      (fun _ => mul_nonneg nn (add_nonneg (p.mass_nonneg _) (p.mass_nonneg _)))
      (fun y => by
        rw [norm_sub_rev, ← mul_sub]
        exact a.step m j k e _ _ (by ring))
      (by obtain ⟨b, hb⟩ := a.left; exact ⟨-b, fun y hy => hb _ (by linarith)⟩) (-x)
    rw [norm_sub_rev]
    rwa [neg_neg] at t
  · rw [← sub_zero (q x)]
    refine telescope q 0 (fun y => 121 * K * (2 * p.mass M - tail p M y)) ?_ ?_ a.right x
    · exact fun y => mul_nonneg nn (by
        unfold tail
        linarith [p.mass_lower_le (y - 0.02) M, p.mass_lower_le (y + 0.02) M])
    · intro y
      rw [← mul_sub, sub_sub_sub_cancel_left]
      exact a.step m j k e _ _ rfl

variable {G R : D} {φ δ : ℝ}

private lemma narrow (low : p.mass (p.lower (φ - 0.10) G) ≤ δ)
    (high : p.mass (p.upper (φ + 0.10) G) ≤ δ)
    {f : G ⟶ M} (c : p.cost f ≤ δ) :
    (∀ x ≤ φ - 0.14, p.mass (p.lower x M) ≤ 50 * δ) ∧
    (∀ x, φ + 0.14 ≤ x → p.mass (p.upper x M) ≤ 50 * δ) := by
  obtain ⟨X, _, t⟩ := D.cone f
  rw [p.cost_eq t] at c
  have pos : (0:ℝ) < 0.04 := by norm_num
  have tc : tailConst 0.04 = 25 := by norm_num [tailConst]
  constructor
  · intro x hx
    refine (p.mass_lower_triangle _ pos t.ext).trans ?_
    rw [tc]
    have a : x + 0.04 ≤ φ - 0.10 := by linarith
    linarith [p.monotone_mass_lower G a, p.mass_lower_le (x + 0.04) X]
  · intro x hx
    refine (p.mass_upper_triangle _ pos t.ext).trans ?_
    rw [tc]
    have a : φ + 0.10 ≤ x - 0.04 := by linarith
    linarith [p.antitone_mass_upper G a, p.mass_upper_le (x - 0.04) X]

variable (m : Measured p r K) (i : G ⟶ H) (j : H ⟶ M) (k : M ⟶ H') (l : H' ⟶ R)
    (e : j ≫ k = h)
    (cm : p.cost (i ≫ j) ≤ δ)
    (cr : p.cost (i ≫ j ≫ k ≫ l) ≤ δ)
    (low : p.mass (p.lower (φ - 0.10) G) ≤ δ)
    (high : p.mass (p.upper (φ + 0.10) G) ≤ δ)

include m e cm cr low high

private lemma center (layer : Layer p r h φ w) :
    ‖w - r M‖ ≤ 120 * K * (52 * δ) := by
  obtain ⟨S,T,U,V,B,s,_,_,t,_,_,ts,tt,hs,lt,lu,hv,fg,part,rfl⟩ := layer
  refine square m hs lt (j := s ≫ j) (k := k ≫ t) ?_ part ?_
  · rw [fg, Category.assoc, ← Category.assoc j, e]
  have hd := (p.mass_nonneg _).trans low
  constructor
  · have c := p.cut (φ - 0.10) G
    obtain ⟨a, _, tri⟩ := c.ext
    obtain ⟨d, eq⟩ := p.lift ts (p.low_mono lu (by linarith)) c.high (a ≫ i)
    refine ⟨_, d, p.high_mono c.high (by linarith), ?_⟩
    rw [← Category.assoc, eq, Category.assoc]
    refine (p.cost_comp_le ..).trans ?_
    rw [p.cost_eq tri]
    linarith
  · have c := p.cut (φ + 0.14) R
    obtain ⟨_, a, tri⟩ := c.ext
    obtain ⟨d, eq⟩ := p.desc tt hv c.low (l ≫ a)
    refine ⟨_, d, p.low_mono c.low (by linarith), ?_⟩
    rw [Category.assoc, eq, ← Category.assoc]
    refine (p.cost_comp_le ..).trans ?_
    rw [p.cost_eq' tri]
    have hi := (narrow low high cr).2 _ le_rfl
    have u := p.cost_right_le (i ≫ j) (k ≫ l)
    rw [Category.assoc] at u
    linarith

public lemma sum_estimate (a : Account p r h q z) :
    ‖z - r M‖ ≤ 10^12 * K * δ := by
  have hd := (p.mass_nonneg _).trans low
  have nn : 0 ≤ 121 * K := by have := m.nonneg; positivity
  have tails := narrow low high cm
  have left : tail p M (φ - 0.16) ≤ 100 * δ := by
    unfold tail
    linarith [tails.1 (φ - 0.16 - 0.02) (by linarith), tails.1 (φ - 0.16 + 0.02) (by linarith)]
  have right : 2 * p.mass M - tail p M (φ + 0.16) ≤ 100 * δ := by
    unfold tail
    linarith [tails.2 (φ + 0.16 - 0.02) (by linarith), tails.2 (φ + 0.16 + 0.02) (by linarith),
      p.mass_cut (φ + 0.16 - 0.02) M, p.mass_cut (φ + 0.16 + 0.02) M]
  rw [show z - r M = z - q (φ - 0.16) + (q (φ - 0.16) - q (φ + 0.16) - r M) +
      q (φ + 0.16) by abel]
  have x := (exterior a m j k e _).1.trans (mul_le_mul_of_nonneg_left left nn)
  have y := (exterior a m j k e _).2.trans (mul_le_mul_of_nonneg_left right nn)
  have c := center m i j k l e cm cr low high (a.layer φ)
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add x c)) y).trans ?_)
  linarith [mul_nonneg m.nonneg hd]

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect
