module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Cleaning
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Gap
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Trim
import OAI.ArithmeticGeometry.Langlands.FF.B.WittMaps
import OAI.NumberTheory.Langlands.Witt.Laurent.Fil
import OAI.NumberTheory.Langlands.Tower.TiltOps

/-!
# Paying to move wider

Take a number of cycles reaching a slightly wider radius than the target.
After charging for them we trim there.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF Filter _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]

section

variable [Theory] {x : Plus p} {c r : ℝ}

lemma gauss_twist (hr : 0 < r) (k : ℕ) (x : Plus p) :
    B.gauss r (twist k x) = B.gauss (r * p ^ k) x := by
  induction k generalizing x with
  | zero => rw [twist_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [twist_add, ih, twist_one, B.frob_apply, B.gauss_phi, zpow_one,
      mul_assoc, pow_succ]
    exact mul_pos hr (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k)

lemma G.twist_wide (hx : G 1 x c) (k : ℕ) :
    G (pRad p k) (twist k x) c := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [G, gauss_twist (pRad_pos ..), pRad_nat, inv_pow, inv_mul_cancel₀ (pow_ne_zero k hp)]
  exact hx

lemma of_shift (j : ℕ) (h : G r ((p : Plus p)^j * x) c) : G r x (c-j) := by
  rw [G, B.gauss_mul, B.gauss_pow, B.gauss_p, ← pRad_nat] at h
  rwa [G, ← mul_le_mul_iff_right₀ (pRad_pos p j), ← pRad_add, add_sub_cancel]

lemma twist_eig {w : Grade} (hx : Eig w x) (n : ℕ) :
    twist (w.h*n) x = p^(w.d*n) * x := by
  induction n with
  | zero => rw [mul_zero, mul_zero, twist_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [Nat.mul_succ, twist_add, hx, map_mul, map_pow, map_natCast, ih,
      ← mul_assoc, ← pow_add, add_comm, Nat.mul_succ]

end

omit [Fact p.Prime] in
lemma width {s : Stage} {a : Side} {r : ℝ} (hr : 0 < r) (h : s.b+1 ≤ σ p s a / r) :
    r ≤ σ p s a :=
  (one_le_div hr).mp ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h)

lemma packed [Theory] [WittData] {w : Grade} {x : Plus p} (hx : Eig w x)
    (K : ℕ) (δ : ℝ) (hd : 0 < δ) (a : Side) :
    ∀ᶠ s in large K, Packed w x s (pad δ s) a := by
  obtain ⟨c,hc⟩ := exists_G 1 x
  filter_upwards [gap (p := p) K w a δ hd (1-c)] with s hs
  obtain ⟨n,hr,hgap⟩ := hs
  have h := hc.twist_wide (w.h*n)
  rw [twist_eig hx] at h
  have h' := of_shift _ h
  refine ⟨((h'.shift _).move (pRad_pos ..) (width (pRad_pos ..) hr)).mono ?_,fun u hu =>
    exists_rep (pRad_pos ..) hr ((h'.shift _).mono ?_)⟩
  all_goals push_cast; linarith

variable [Theory] [WittData]

lemma transport {S : Set (Cp p)} {T : Tower (Cp p) S}
    {z : T.X → LInt p} (hz : Digits T z) (k j : ℕ) :
    ∃ y, Digits T y ∧ ∀ x, liftInt (y x) = p^j * twist k (liftInt (z x)) := by
  induction k with
  | zero =>
    refine ⟨fun x => p^j * z x, fun i => ?_, fun x => ?_⟩
    · simp only [← Laurent.pz_natCast, Laurent.digit_pz_mul]
      exact hz _
    · rw [map_mul, map_pow, map_natCast, twist_zero]
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨fun x => Laurent.frob (y x), fun i => ?_, fun x => ?_⟩
    · simp only [Laurent.digit_frob]
      exact (hy i).pow _
    · have e : liftInt (Laurent.frob (y x)) = B.frob _ _ (liftInt (y x)) :=
        (B.frob_ofLaurent _).symm
      rw [e, he, map_mul, map_pow, map_natCast, add_comm, twist_add, twist_one]

public theorem extraction (clean : Cleaning p) : Extraction p := by
  refine ⟨fun hx => packed hx, ?_⟩
  intro b w N f hf K δ hd J hJ
  obtain ⟨c,hc⟩ := clean hf K J hJ
  filter_upwards [hc, gap (p := p) K w .terminal δ hd (max 0 (1-c))]
    with s hc' hs R u hu
  obtain ⟨n,hr,hgap⟩ := hs
  obtain ⟨z,hz,hb,hf'⟩ := hc' R
  simp only [span, add_max, max_le_iff] at hgap
  obtain ⟨j,hj⟩ : ∃ j, u + pad δ s = j + w.d*n :=
    Nat.exists_eq_add_of_le' (by
      exact_mod_cast (by linarith [hu.cost] :
        w.d * (n : ℝ) ≤ u + pad δ s))
  have hje : (u : ℝ) + pad δ s = j + w.d*n := by exact_mod_cast hj
  obtain ⟨y,hy,e⟩ := transport hz (w.h*n) j
  refine ⟨_,hy.trim,fun x g hg => ?_⟩
  have hxy : G (pRad p ((w.h*n : ℕ) : ℝ)) (liftInt (y x)) 1 := by
    rw [e]
    exact (((hb x).twist_wide _).shift j).mono (by linarith [hu.cost])
  refine G.trans (rep_trim (pRad_pos ..) hr hxy) ?_
  rw [e, hj, pow_add, mul_assoc, ← twist_eig (hf.eig g), ← mul_sub, ← map_sub]
  exact ((((hf' x g hg).twist_wide _).shift j).move (pRad_pos ..)
    (width (pRad_pos ..) hr)).mono (by linarith [hu.order])

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
