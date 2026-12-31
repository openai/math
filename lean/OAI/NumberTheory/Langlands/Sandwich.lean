module

public import OAI.NumberTheory.Langlands.WireSys.Fees.Fee
public import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.LinearAlgebra.Langlands.BinaryPolar
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Fee extraction by sandwich

An aid to `fc:C:rational`. Suppose a cut T in X Y contains x×A
and lies under x×Y ∨ X×B. Its fees are at least fees(x) multiplied
by (rank A − rank B). Use binary polarization on Y; submodularity
along with the Lipschitz bound suffices.
-/

namespace OAI.NumberTheory.Langlands

open LinearAlgebra.Langlands

private theorem polar (P : ℝ → ℝ → ℝ → Prop)
    {M c : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ M)
    (bounds : ∀ {p q r}, P p q r →
      0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ r ∧
      c ≤ r + M * ((1 - p) + q))
    (step : ∀ {p q r}, P p q r →
      ∃ a b, P (p * p) (q * q) a ∧ P (p + p - p * p) (q + q - q * q) b ∧ a + b ≤ r + r)
    {p q r} (h : P p q r) : c * (p - q) ≤ r := by
  let R (q s : ℝ) := ∃ p r, P p q r ∧ s = r + M * (1 - p) - c * (1 - q)
  have bp : BinaryPolar R := {
    nonneg := by rintro _ _ ⟨_, _, h, -⟩; exact (bounds h).2.2.1
    le_one := by rintro _ _ ⟨_, _, h, -⟩; exact (bounds h).2.2.2.1
    step := by
      rintro q _ ⟨p, r, h, rfl⟩
      obtain ⟨_, _, ha, hb, ab⟩ := step h
      exact ⟨_, _, ⟨_, _, ha, rfl⟩, ⟨_, _, hb, rfl⟩, by linarith only [ab]⟩
  }
  have hr {q s} : R q s → 0 ≤ s := by
    apply bp.cost_nonneg (M := M) (N := c)
    · rintro _ _ ⟨_, _, h, rfl⟩
      linarith only [(bounds h).2.2.2.2.2, mul_nonneg hc (bounds h).2.2.1]
    · rintro _ _ ⟨_, _, h, rfl⟩
      linarith only [(bounds h).2.2.2.2.1, mul_nonneg hm (sub_nonneg.mpr (bounds h).2.1)]
  let Q (p s : ℝ) := ∃ q r, P p q r ∧ s = r - c * (p - q)
  have bp : BinaryPolar Q := {
    nonneg := by rintro _ _ ⟨_, _, h, -⟩; exact (bounds h).1
    le_one := by rintro _ _ ⟨_, _, h, -⟩; exact (bounds h).2.1
    step := by
      rintro p _ ⟨q, r, h, rfl⟩
      obtain ⟨_, _, ha, hb, ab⟩ := step h
      exact ⟨_, _, ⟨_, _, ha, rfl⟩, ⟨_, _, hb, rfl⟩, by linarith only [ab]⟩
  }
  refine sub_nonneg.mp (bp.cost_nonneg (M := c) (N := M-c) ?_ ?_ ⟨_, _, h, rfl⟩)
  · rintro _ _ ⟨_, _, h, rfl⟩
    linarith only [(bounds h).2.2.2.2.1, mul_nonneg hc (bounds h).2.2.1]
  · rintro _ _ ⟨_, _, h, rfl⟩
    linarith only [hr ⟨_, _, h, rfl⟩]

namespace IndepPair

variable {L M N : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [Lattice N] [BoundedOrder N] [Ranked N] (P : IndepPair L M N)

private theorem band_rk (x y) : rk (P.left x ⊔ P.right y) =
    rk x * rk (⊤ : M) + (rk (⊤ : L) - rk x) * rk y := by
  have h := rk_sup_add_rk_inf (P.left x) (P.right y)
  rw [P.rk_inf, rk_left, rk_right] at h
  linarith

public theorem band_inf (x y y') :
    P.left x ⊔ P.right (y ⊓ y') = (P.left x ⊔ P.right y) ⊓ (P.left x ⊔ P.right y') := by
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [map_inf]
    exact le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _)
  have h := rk_sup_add_rk_inf (P.left x ⊔ P.right y) (P.left x ⊔ P.right y')
  rw [sup_sup_sup_comm, sup_idem, ← map_sup, band_rk, band_rk, band_rk] at h
  rw [band_rk]
  linarith only [h, congrArg ((rk (⊤ : L) - rk x) * ·) (rk_sup_add_rk_inf y y')]

private def Span (x : L) (y z : M) (t : N) : Prop :=
  P.left x ⊓ P.right y ≤ t ∧ t ≤ P.left x ⊔ P.right z

variable {P} {x : L} {y z y' z' : M} {t t' : N}

private lemma Span.inf (h : P.Span x y z t) (h' : P.Span x y' z' t') :
    P.Span x (y ⊓ y') (z ⊓ z') (t ⊓ t') := by
  constructor
  · rw [map_inf]
    exact le_inf ((inf_le_inf le_rfl inf_le_left).trans h.1)
      ((inf_le_inf le_rfl inf_le_right).trans h'.1)
  · rw [P.band_inf]
    exact inf_le_inf h.2 h'.2

private lemma Span.sup (h : P.Span x y z t) (h' : P.Span x y' z' t') :
    P.Span x (y ⊔ y') (z ⊔ z') (t ⊔ t') := by
  constructor
  · change P.rect _ _ ≤ _
    rw [rect_sup]
    exact sup_le_sup h.1 h'.1
  · rw [map_sup]
    exact sup_le (h.2.trans (sup_le_sup le_rfl le_sup_left))
      (h'.2.trans (sup_le_sup le_rfl le_sup_right))

private lemma Span.dist (h : P.Span x y z t) (hx : 0 ≤ rk x) (hz : 0 ≤ rk z) :
    rdist (P.left x) t ≤ rk (⊤ : L) * (rk (⊤ : M) - rk y + rk z) := by
  rw [rdist_eq]
  refine (sub_le_sub (rk_mono (sup_le le_sup_left h.2)) (rk_mono (le_inf inf_le_left h.1))).trans ?_
  rw [band_rk, P.rk_inf]
  nlinarith [rk_mono (le_top (a := x)), rk_mono (le_top (a := y))]

end IndepPair

namespace WireSys.Fees

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} [S.Independent]
  (F : S.Fees) {X : C} (x : S.pred X)

private def Pass (p q r : ℝ) : Prop :=
  ∃ (Y : C) (y z : S.pred Y) (t : S.pred (X ⊗ₒ Y)), 0 < S.mass Y ∧
    (S.pair X Y).Span x y z t ∧ rk y = p * S.mass Y ∧ rk z = q * S.mass Y ∧
    F.fee t = r * S.mass Y

private theorem pass_bounds {p q r : ℝ} (k : F.Pass x p q r) :
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ r ∧
      F.fee x ≤ r + S.mass X * ((1 - p) + q) := by
  rcases k with ⟨Y, y, z, t, hy, h, he, hd, hc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply le_of_mul_le_mul_right _ hy
  · rw [← he, zero_mul]; exact S.rk_nonneg _
  · rw [← he, one_mul]; exact S.rk_le_mass _
  · rw [← hd, zero_mul]; exact S.rk_nonneg _
  · rw [← hd, one_mul]; exact S.rk_le_mass _
  · rw [← hc, zero_mul]; exact F.fee.nonneg _
  · rw [add_mul, ← hc, ← F.cyl]
    apply (F.fee.lip _ _).trans
    gcongr
    refine (h.dist (S.rk_nonneg _) (S.rk_nonneg _)).trans ?_
    rw [he, hd, S.rk_top, S.rk_top]; exact le_of_eq (by ring)

private theorem pass_step {p q r : ℝ} (k : F.Pass x p q r) :
    ∃ a b, F.Pass x (p * p) (q * q) a ∧ F.Pass x (p + p - p * p) (q + q - q * q) b ∧ a + b ≤ r + r := by
  rcases k with ⟨Y, y, z, t, hy, h, he, hd, hc⟩
  let P := S.pair X Y
  let Q := S.pair Y Y
  let T := S.pair X (Y ⊗ₒ Y)
  let s := @rankCyl12 _ _ S Y X Y
  let u := @rankCyl13 _ _ S Y X Y
  have ls : s (P.left x) = T.left x := S.ten.cyl_assoc ..
  have rs (a) : s (P.right a) = T.right (Q.left a) := (S.ten.lcyl_cyl_eq ..).symm
  have us (b) : u b = S.map (X ◁ₐ (tBraid Y Y).hom) (s b) := rfl
  have lu : u (P.left x) = T.left x := by rw [us, ls]; exact S.ten.cyl_iso _ _
  have ru (a) : u (P.right a) = T.right (Q.right a) := by
    rw [us, rs]; exact (S.ten.lcyl_map _ _ _).symm
  have hs : T.Span x (Q.left y) (Q.left z) (s t) :=
    ⟨by rw [← rs, ← ls, ← map_inf]; exact s.monotone h.1,
     by rw [← rs, ← ls, ← map_sup]; exact s.monotone h.2⟩
  have hu : T.Span x (Q.right y) (Q.right z) (u t) :=
    ⟨by rw [← ru, ← lu, ← map_inf]; exact u.monotone h.1,
     by rw [← ru, ← lu, ← map_sup]; exact u.monotone h.2⟩
  have cs : F.fee (s t) = r * S.mass (Y ⊗ₒ Y) := calc
    _ = F.fee (S.ten.cyl Y t) := F.map_iso (tAssoc ..) _
    _ = _ := by rw [F.cyl, hc, mul_assoc, S.mass_tensor]
  have cu : F.fee (u t) = F.fee (s t) :=
    F.map_iso ((IsoA.refl X).tensor (tBraid Y Y)) _
  have ri (b) (k) (hk : rk b = k * S.mass Y) :
      rk (Q.left b ⊓ Q.right b) = k * k * S.mass (Y ⊗ₒ Y) := by
    rw [Q.rk_inf, hk, S.mass_tensor]; ring
  have rsup (b) (k) (hk : rk b = k * S.mass Y) :
      rk (Q.left b ⊔ Q.right b) = (k + k - k * k) * S.mass (Y ⊗ₒ Y) := by
    rw [Q.band_rk, hk, S.rk_top, S.mass_tensor]; ring
  have pos : 0 < S.mass (Y ⊗ₒ Y) := by rw [S.mass_tensor]; positivity
  refine ⟨F.fee (s t ⊓ u t) / _, F.fee (s t ⊔ u t) / _,
    ⟨_, _, _, _, pos, hs.inf hu, ri _ _ he, ri _ _ hd, (div_mul_cancel₀ _ pos.ne').symm⟩,
    ⟨_, _, _, _, pos, hs.sup hu, rsup _ _ he, rsup _ _ hd, (div_mul_cancel₀ _ pos.ne').symm⟩, ?_⟩
  rw [← add_div, div_le_iff₀ pos, add_mul, add_comm]
  simpa only [cu, cs] using F.fee.submod (s t) (u t)

/-- Sandwich lower bound on entangled fees via a unary test cut. -/
public theorem sandwich {Y : C} (hy : 0 < S.mass Y) (y z : S.pred Y)
    (t : S.pred (X ⊗ₒ Y))
    (lo : S.ten.cyl Y x ⊓ S.ten.lcyl X y ≤ t)
    (hi : t ≤ S.ten.cyl Y x ⊔ S.ten.lcyl X z) :
    F.fee x * (rk y - rk z) ≤ F.fee t := by
  have k : F.Pass x (rk y / S.mass Y) (rk z / S.mass Y) (F.fee t / S.mass Y) :=
    ⟨_, y, z, t, hy, ⟨lo, hi⟩, (div_mul_cancel₀ _ hy.ne').symm,
      (div_mul_cancel₀ _ hy.ne').symm, (div_mul_cancel₀ _ hy.ne').symm⟩
  have h := polar _ (F.fee.nonneg x) (S.mass_nonneg X) (F.pass_bounds x) (F.pass_step x) k
  rwa [← sub_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hy] at h

end OAI.NumberTheory.Langlands.WireSys.Fees
