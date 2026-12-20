module

public import OAI.NumberTheory.RankCircuits.Window.End.Gaps

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


private lemma sep_pair {X D : ℝ} (hX : 100 < X) {F}
    (h : SepBound X D F) (a b : Bool) (hs : F a b X = F b a X) :
    F a b X ≤ D := by
  let x (i : Fin 2) := if i = 0 then 0 else X
  let s := (Finset.univ : Finset (Fin 2))
  have hx : 0 ≤ X := by linarith
  have sep : Separated s x := by
    constructor
    · intro i _ j _ h
      fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
      all_goals simpa [x, abs_of_nonneg hx]
    · intro i _ j _ k _ h u v hu hv _
      have aux {n : ℕ} (hn : 0 < n) : (10:ℝ) < n*X :=
        (by linarith : (10:ℝ) < X).trans_le
          (le_mul_of_one_le_left hx (by exact_mod_cast hn))
      have h₁ := aux hu
      have h₂ := aux hv
      fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
      all_goals
        fin_cases k <;> simp [x, add_mul, abs_of_pos (by linarith : (0:ℝ) < u*X),
          abs_of_pos (by linarith : (0:ℝ) < v*X)] <;> assumption
  specialize h 2 s x (fun _ => 1) (fun i => if i = 0 then a else b)
    (fun i _ => by unfold x; split <;> simp [hx]) sep (fun _ => zero_lt_one)
  rw [off, show s.offDiag = {(0,1),(1,0)} by unfold s; decide] at h
  simp [x, s, abs_of_nonneg hx] at h
  linarith

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Color} {X : ℝ}

private lemma abs_echo {P : Palette} {ζ g B : ℝ}
    (h : LayoutBound S θ χ true P X X (X^10) 0 ζ g)
    (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hx : 100 < X)
    (h₀ : |P.scalar X S θ X| ≤ B)
    (h₁ : |exp (-g/2) * P.scalar X S θ (g+X)| ≤ B)
    (h₂ : |exp (-g/2) * P.scalar X S θ (g-X)| ≤ B) :
    |P.angular S θ χ X +
      ζ * exp (-g/2) * (P.angular S θ χ (g+X) + P.angular S θ χ (g-X))| ≤
        X^10 + 1 + 3*B := by
  have hp := sep_pair hx (h.sep ht) false false rfl
  have hn := sep_pair hx (h.sep ht) false true rfl
  simp [mark, Palette.echoAvg, Palette.cellAvg] at hp hn
  have hi : X⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hx])
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith only [hp,hn,hi,h₀,h₁,h₂]

private lemma scaled_mass {M g d : ℝ} (hM : 0 < M)
    (hm : mass S d ≤ M * exp (d/2)) (hd : d ≤ g+X) :
    exp (-g/2) * mass S d ≤ M * exp (X/2) := calc
  _ ≤ exp (-g/2) * (M * exp (d/2)) := by gcongr
  _ ≤ _ := by rw [mul_left_comm, ← exp_add]; gcongr; linarith

private lemma scaled_scalar (P : Palette) (hx : 0 ≤ X) {M g d C : ℝ} (hM : 0 < M)
    (hm : mass S d ≤ M * exp (d/2)) (hd : d ≤ g+X)
    (hz : |exp (-g/2) * Z S d| ≤ C) :
    |exp (-g/2) * P.scalar X S θ d| ≤ (2 * (bank X * 2))^2 * C + M * 2 := by
  rw [Palette.scalar, mul_add]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [mul_left_comm, abs_mul]
    exact mul_le_mul (P.zCoeff_le X) hz (abs_nonneg _) (sq_nonneg _)
  · rw [mul_left_comm, abs_mul, abs_of_nonneg (jitWeight_nonneg _),
      abs_mul, abs_of_pos (exp_pos _)]
    have hmb : exp (-g/2) * |P.mixedAvg S θ (jitter X) d| ≤ M * exp (X/2) * 2 :=
      (mul_le_mul_of_nonneg_left (P.mixedAvg_le ..) (exp_pos _).le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (scaled_mass hM hm hd) (by norm_num))
    apply (mul_le_mul (jitWeight_le hx) hmb (by positivity) (exp_pos _).le).trans
    rw [← mul_assoc, mul_left_comm, ← exp_add]
    gcongr
    exact mul_le_of_le_one_right hM.le (exp_le_one_iff.mpr (by linarith))

private lemma angular_lip (P : Palette) {M g d d' ε : ℝ} (hM : 0 < M)
    (hm : mass S d ≤ M * exp (d/2)) (hd : d ≤ g+X)
    (he : ε ≤ 1/2) (he' : M*exp (X/2) * ε ≤ 1) (hg : |d-d'| ≤ ε) :
    |exp (-g/2) * (P.angular S θ χ d - P.angular S θ χ d')| ≤ 2 := by
  rw [abs_mul, abs_of_pos (exp_pos _), abs_sub_comm]
  rw [abs_sub_comm] at hg
  apply (mul_le_mul_of_nonneg_left (P.mixedAvg_lip _ _ _ (hg.trans he)) (exp_pos _).le).trans
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_of_le_one_left (by norm_num)
    ((mul_le_mul (scaled_mass hM hm hd) hg (abs_nonneg _) (by positivity)).trans he')

private lemma cancel {x a b u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |x + u*a| ≤ D) (hb : |x - v*b| ≤ D)
    (hc : |u*(a-b)| ≤ 4) : |x| ≤ D + 4 := by
  rw [abs_le] at *
  rcases le_total 0 b with h|h
  · constructor <;> linarith [mul_nonneg hu h, mul_nonneg hv h]
  · constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos hu h,
      mul_nonpos_of_nonneg_of_nonpos hv h]

lemma angular_poly (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) (hs : CellShort S θ χ) :
    ∃ n : ℕ, ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4*X^4 → P.n ≤ exp (2*X) →
      |P.angular S θ χ X| ≤ X^n := by
  obtain ⟨M,hM,hm⟩ := hf.patch_mass
  let C (X : ℝ) := 1 + |Z S X|
  let B (X : ℝ) := (2 * (bank X * 2))^2 * C X + M * 2
  have hz := growth_of_poly hf.poly_Z
  have hc : PowGrowth C :=
    (PowGrowth.const 1).add (hz.mono (.of_forall (fun _ => by simp)))
  have hp : PowGrowth (fun X => X^10 + 1 + 3*B X + 4) := by
    unfold B bank; fun_prop
  obtain ⟨n,hp⟩ := hp
  refine ⟨n, ?_⟩
  filter_upwards [hs, hp, eventually_gt_atTop 100] with X hs hp hx P hcap hn
  apply le_trans _ ((le_abs_self _).trans hp)
  have hx0 : 0 ≤ X := by linarith only [hx]
  have hC : 0 < C X := by unfold C; positivity
  let ε := min (1/2) (1 / (M*exp (X/2)))
  have he : ε ≤ 1/2 := min_le_left ..
  have he' : M*exp (X/2) * ε ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  let a g := P.angular S θ χ (g+X) + P.angular S θ χ (g-X)
  have goal : ∀ᶠ g in atTop, ∀ ζ,
      LayoutBound S θ χ true P X X (X^10) 0 ζ g →
      |P.angular S θ χ X + ζ * exp (-g/2) * a g| ≤ X^10 + 1 + 3*B X := by
    filter_upwards [hz.gap X hC] with g hg ζ hb
    have lo : g-X ≤ g+X := by linarith only [hx0]
    apply abs_echo hb ht hx
    · simpa using scaled_scalar (θ := θ) (g := 0) (C := C X) P hx0 hM (hm X)
        (by simp) (by simp [C])
    · exact scaled_scalar P hx0 hM (hm _) le_rfl (hg _ lo le_rfl)
    · exact scaled_scalar P hx0 hM (hm _) lo (hg _ le_rfl lo)
  obtain ⟨g,k,hg,hk,hgk,b,b'⟩ := (hs P hcap hn 1 (.inl rfl)).gaps
    (hs P hcap hn (-1) (.inr rfl)) hS ht goal (by unfold ε; positivity : 0 < ε)
  specialize hg 1 b
  specialize hk (-1) b'
  rw [one_mul] at hg
  rw [neg_one_mul, neg_mul, ← sub_eq_add_neg] at hk
  apply cancel (exp_pos _).le (exp_pos _).le hg hk
  unfold a
  rw [add_sub_add_comm, mul_add, show (4:ℝ) = 2+2 by norm_num]
  exact (abs_add_le ..).trans (add_le_add
    (angular_lip P hM (hm _) le_rfl he he' (by simpa))
    (angular_lip P hM (hm _) (by linarith only [hx0]) he he' (by simpa)))

end OAI.NumberTheory.RankCircuits.Window
