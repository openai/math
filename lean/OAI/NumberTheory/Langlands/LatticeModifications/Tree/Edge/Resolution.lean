module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Defs
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.MassBasic
import OAI.ArithmeticGeometry.Langlands.Slot.SlotAngle
import Mathlib.Tactic.Linarith

/-!
# The two tree box arguments

The lower argument gives resolution by seed complexes outside a controlled
tail error. The upper one is used for the opposite degree bound.

Cf. P4 `trees:degree`, `trees:tail`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Edge

open ArithmeticGeometry.Langlands

open UpperHalfPlane CategoryTheory

variable {S T : Type} {w : S → ℝ} {v : T → ℝ} {V W : Ac.{0}}
  {X : Node w V} {Y : Node v W} {G : X.Act ⥤ Y.Act} {N : Type} {t : T}
  {e : Edge X Y G t N}

/-- Final evaluation after this edge. -/
abbrev ev (_e : Edge X Y G t N) (A : X.Act) : Y.Coef := (Y.Γ t).obj (G.obj A)

/-- Admits approximation by raw complexes as measured by final evaluation. -/
def Resolved (e : Edge X Y G t N) (Seed : ℝ → X.Act → Prop) (c : ℝ) (A : X.Act) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P Q, X.Act.ext P A Q ∧ X.Raw Seed c P ∧
    Y.Q.J 0 (e.ev Q) ≤ ε

variable [Abel V] [Measured V] [Abel W] [Measured W]
  {Seed : ℝ → X.Act → Prop} {d : ℕ} {c l : ℝ}

private lemma cut_bound
    (hX : X.Basis Seed d)
    {z : ℍ} {x : ℝ} (hx : l < x) (h : d * (1 - Slot.angle z x) < 1/6) :
    ∃ (s : Finset S) (C : ℝ), (∀ t ∈ s, l < w t) ∧ 0 < C ∧
      ∀ (A : X.Act) {f}, 0 ≤ f → (∀ t ∈ s, X.Q.J 1 ((X.Γ t).obj A) ≤ f) →
      (X.P z).mass ((X.P z).lower (-1/3) A) ≤ C * f := by
  obtain ⟨b, hb⟩ := hX.boxes
  obtain ⟨s, hs, bound⟩ := hb.recover_lower z x (sub_pos.mpr hx) (by norm_num : (0:ℝ) < 1/6)
  have ok q (hq : q ∈ s) : l < w q := by linarith only [(abs_lt.mp (hs q hq)).1]
  refine ⟨s, _, ok, b.recover_pos z x (x-l) (1/6), ?_⟩
  intro A f hf hA
  let p := -1/3 + (d * (1 - Slot.angle z x) + 1/6)
  have pp : (-1/3 : ℝ) = p - (d * (1 - Slot.angle z x) + 1/6) :=
    (add_sub_cancel_right ..).symm
  rw [pp]
  refine bound A p hf (fun q hq => ?_)
  have hpos := mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr (Slot.angle_le_one z x))
  rw [hX.zeroth.integral.mass_lower_eq_J 1]
  · exact hA q hq
  · dsimp [p]
    push_cast
    linarith only [hpos]
  · dsimp [p]
    push_cast
    linarith only [h]

private lemma resolved_of_high
    (hX : X.Basis Seed d) (he : e.Law Seed c)
    {z : ℍ} {x : ℝ} (hx : -z.re < x) (hxc : x < c)
    (hang : d * Slot.angle z x < 1/2)
    {D : ℝ} (hp : 0 < D)
    (heval : ∀ p A, (X.P z).Ge p A → Y.Q.Ge (p - 1/3) (e.ev A))
    (hm : ∀ A, Y.Q.mass (e.ev A) ≤ D * (X.P z).mass A)
    {A} (ha : (X.P z).High (-1/3) A) :
    e.Resolved Seed c A := by
  intro ε hε
  obtain ⟨P, Q, ht, hP, herr⟩ := hX.generate hx hxc hang ha (ε/D) (div_pos hε hp)
  refine ⟨P, Q, ht, hP, ?_⟩
  have hc := (X.P z).cut 1 Q
  have hh := heval 1 _ ((X.P z).high_ge hc.high)
  have step := Y.Q.mass_lower_of_ext_high (hc.ext.map he.exact)
    (hh (by norm_num : -(0:ℤ) < (1:ℝ) - 1/3))
  apply le_trans step.le
  apply le_trans (Y.Q.mass_lower_le _ _)
  apply le_trans (hm _)
  rw [mul_comm, ← le_div_iff₀ hp]
  exact herr

/-- One finite tail box controls both the final-evaluation tail and
the final-evaluation mass error of approximation by a resolved object. -/
theorem lower_resolution (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c) :
    ∃ (C : ℝ) (s : Finset S), 0 < C ∧ (∀ q ∈ s, l < w q) ∧
      ∀ (A : X.Act) {f}, 0 ≤ f →
        (∀ q ∈ s, X.Q.J 1 ((X.Γ q).obj A) ≤ f) →
        Y.Q.J 1 (e.ev A) ≤ C * f ∧
        ∃ H K, X.Act.ext H A K ∧ e.Resolved Seed c H ∧ Y.Q.mass (e.ev K) ≤ C * f := by
  -- Choose x for the tail, p center, y for the resolution.
  obtain ⟨p, hp, hp'⟩ := exists_between hc
  obtain ⟨x, hx, hx'⟩ := exists_between hp
  obtain ⟨y, hy, hy'⟩ := exists_between hp'
  have hδ : (0:ℝ) < 1/6 := by norm_num
  have hr := Slot.reach_pos d hδ
  obtain ⟨z, D, hz, hgap, hD, hge, hmass⟩ :=
    he.prices.lower hp' (div_pos (lt_min (sub_pos.mpr hx') (sub_pos.mpr hy)) hr)
  rw [lt_div_iff₀ hr, mul_comm, lt_min_iff, ←hz] at hgap
  have ax : d * (1 - Slot.angle z x) < 1/6 :=
    Slot.complement_small hδ (by linarith only [hgap.1])
  have ay : d * Slot.angle z y < 1/6 :=
    Slot.angle_small hδ (by linarith only [hgap.2])
  obtain ⟨s, C, hs, hC, hbound⟩ := cut_bound hX hx ax
  refine ⟨D * C, s, mul_pos hD hC, hs, ?_⟩
  intro A f hf hA
  have cut := (X.P z).cut (-1/3) A
  have err : Y.Q.mass (e.ev ((X.P z).lower (-1/3) A)) ≤ D * C * f := by
    rw [mul_assoc]
    exact (hmass _).trans (mul_le_mul_of_nonneg_left (hbound _ hf hA) hD.le)
  constructor
  · have hh := hge _ _ ((X.P z).high_ge cut.high)
    have hh' := hh (by norm_num : -(1:ℤ) < (-1/3 : ℝ) - 1/3)
    have eq := Y.Q.mass_lower_of_ext_high (cut.ext.map he.exact) hh'
    exact eq.le.trans ((Y.Q.mass_lower_le _ _).trans err)
  · exact ⟨_, _, cut.ext,
      resolved_of_high hX he (hz.trans_lt hy) hy' (ay.trans (by norm_num))
        hD hge hmass cut.high,
      err⟩

/-- If A is pure on all tests in range, it remains so after the edge. -/
theorem degree (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c)
    {A} (ha : ∀ s, l < w s → X.Pure s A) :
    Y.Pure t (G.obj A) := by
  constructor
  · obtain ⟨C, s, _, hs, h⟩ := lower_resolution hX he hc
    rw [← he.zeroth.integral.J_one_eq_zero_iff]
    have f q hq := hX.zeroth.integral.J_one_eq_zero_iff.mpr (ha q (hs q hq)).1
    exact ((h A le_rfl (fun q hq => (f q hq).le)).1.trans
      (mul_zero C).le).antisymm (Y.Q.J_nonneg _ _)
  · -- Recover upper bound on A from a box far right.
    obtain ⟨b, hb⟩ := hX.boxes
    obtain ⟨z, hz⟩ := he.prices.upper
    have hδ : (0:ℝ) < 1/6 := by norm_num
    obtain ⟨x, hx⟩ := exists_gt (max l (Slot.reach d (1/6) * z.im - z.re))
    obtain ⟨hx, hgap⟩ := max_lt_iff.mp hx
    have ax : d * Slot.angle z x < 1/6 :=
      Slot.angle_small hδ (by linarith only [hgap])
    obtain ⟨s, hs, bound⟩ := hb.recover_upper z x (sub_pos.mpr hx) hδ
    have test q (hq : q ∈ s) : l < w q := by
      linarith only [(abs_lt.mp (hs q hq)).1]
    have herr := bound A 0 le_rfl (fun q hq =>
      (X.Q.mass_of_isZero (X.Q.upper_zero (ha _ (test q hq)).2)).le)
    rw [mul_zero] at herr
    have hlow := ((X.P z).cut _ _).low_iff.mpr
      ((X.P z).mass_eq_zero_iff.mp (herr.antisymm ((X.P z).mass_nonneg _)))
    have hstep := hz _ A ((X.P z).low_mono hlow
      (show 0 + (d * Slot.angle z x + 1/6) ≤ 1/3 by linarith only [ax]))
    have iff := he.zeroth.integral.low_iff (p := 1/3 + 1/3) (k := 0)
      (X := e.ev A) (by norm_num) (by norm_num)
    simpa only [Int.cast_zero] using iff.mp hstep

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Edge
