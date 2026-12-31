module

public import OAI.CategoryTheory.Langlands.SeedOrigin
public import OAI.NumberTheory.Langlands.SeedBounded
import OAI.NumberTheory.Langlands.MatIso.MatIsoDecomp
import OAI.NumberTheory.Langlands.NFlag.Rounding

/-!
# Use exact neutral:seed with a binary rational book
-/

public section
namespace OAI.NumberTheory.Langlands.NeutralSeed

open CategoryTheory.Langlands InformationTheory.Langlands

open Real NFlag Finset

variable {C : Ac} [Abel C] [Measured C] [QLinear C]
  {c : ℝ} {d₀ : ℕ}

/-- Strengthening to rational matrices in even dimensions, charging
a factor of eight to the exponential weight (i.e., may use the
ordinary budget then increase all costs by log 8). -/
theorem rational (s : NeutralSeed C c d₀)
    {I : Type} [Fintype I] (hd : d₀ ≤ Fintype.card I) {K : Type*} (e : I ≃ Bool × K)
    {J : Type} [Fintype J] (M : J → Matrix I I ℚ)
    (a : J → ℝ) (ha : ∀ j, 1 ≤ a j) (hs : (∑ j, 8 * exp (- a j)) < 1 / 2) :
    ∃ P : C, 0 < len C P ∧
      ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))) (w : ℕ → ℝ),
        Monotone w ∧
        (∀ i, i ≤ n → |w i| ≤ c⁻¹ * √(log (Fintype.card I))) ∧
        (∀ j, F.RealLoss w (bipro.scalar P (M j)) (c⁻¹ * a j)) ∧
        c * √(log (Fintype.card I)) ≤ F.realSwitch w := by
  choose u v q pu pv h using fun j => MatIso.eight_unimod e (M j)
  let g (z : J × (Bool × Bool × Bool)) := cond z.2.1 (u z.1 z.2.2) (v z.1 z.2.2)
  have pg : ∀ z, (g z).Unimod
    | (_,false,_) => pv _ _
    | (_,true,_) => pu _ _
  have wg : ∑ z : J × (Bool × Bool × Bool), exp (- a z.1) < 1 / 2 := by
    rw [Fintype.sum_prod_type]
    simpa only [sum_const, card_univ, show Fintype.card (Bool × Bool × Bool) = 8 by decide,
      nsmul_eq_mul, Nat.cast_ofNat] using hs
  obtain ⟨P,pp,n,F,w,hw,b,l,t⟩ := s I hd _ g pg (fun z => a z.1) (fun _ => ha _) wg
  refine ⟨P,pp,n,F,w,hw,b,?_,t⟩
  intro j i hi k hk hwg x hx
  rw [h j, bipro.scalar_qsmul, bipro.scalar_sum, Mor.qsmul_apply, Mor.sum_apply]
  apply Sb.qsmul_mem
  refine Sb.sum_mem _ fun p _ => ?_
  rw [bipro.scalar_sub, Mor.sub_apply]
  exact Sb.sub_mem _ (l (j,true,p) i hi k hk hwg hx) (l (j,false,p) i hi k hk hwg hx)

private theorem weight {α : Type*} (b : KraftBook α) :
    (∑ j, 8 * exp (- ((b.cost j : ℝ) + 5))) < 1 / 2 := by
  have h : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  calc
    _ ≤ ∑ j, (1 / 4) * (1 / 2 : ℝ) ^ b.cost j := by
      refine sum_le_sum fun j _ => ?_
      rw [show - ((b.cost j : ℝ) + 5) = ((b.cost j + 5 : ℕ):ℝ) * (-1) by push_cast; ring,
        exp_nat_mul]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le h _) (by norm_num)).trans_eq ?_
      rw [pow_add]; ring
    _ ≤ 1 / 4 := by rw [← mul_sum]; linarith only [b.kraft]
    _ < _ := by norm_num

private theorem toBound (c : ℝ) (hc : 0 < c) (D : ℕ) :
    ∃ B : ℕ, D ≤ B ∧ ∀ (d₀ : ℕ) (A : Ac) [Abel A] [Measured A] [QLinear A],
      NeutralSeed A c d₀ → ∀ d, d₀ ≤ d → B ≤ d →
      ∀ (I : Type) [Fintype I], Fintype.card I = 2 ^ d →
      ∀ b : KraftBook (Matrix I I ℚ),
        ∃ P : A, 0 < len A P ∧
          ∃ (n : ℕ) (F : NFlag n (Sb (copies I P))),
            Origin A c d₀ F ∧
            n^2 ≤ B*d ∧
            b.All (fun M k => F.MatLoss M (B * (k + 1))) ∧
            (d : ℝ) ≤ B * F.switchRms ^ 2 := by
  obtain ⟨B,h⟩ := exists_nat_gt (max (max (D : ℝ) 1) (max (5 / c) (8 / c^2)))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at h
  have b₁ : D ≤ B := by exact_mod_cast h.1.1.le
  have b₂ : 1 ≤ B := by exact_mod_cast h.1.2.le
  have b₃ : 5 * c⁻¹ ≤ B := by simpa [div_eq_mul_inv] using h.2.1.le
  have b₄ : 8 ≤ B * c^2 := (div_le_iff₀ (by positivity)).mp h.2.2.le
  refine ⟨B, b₁, ?_⟩
  intro d₀ A _ _ _ s d h₀ hd I _ hi b
  have hdi : d₀ ≤ Fintype.card I := hi ▸ h₀.trans (Nat.lt_two_pow_self).le
  let e : I ≃ Bool × Fin (2^(d-1)) := Fintype.equivOfCardEq (by
    simp [hi, ← pow_succ', Nat.sub_add_cancel (b₂.trans hd)])
  let a := fun j => (b.cost j : ℝ) + 5
  have ha (j) : 1 ≤ a j := by unfold a; linarith [show (0:ℝ) ≤ b.cost j by positivity]
  obtain ⟨P,pp,n,F,w,hw,bf,l,t⟩ := s.rational hdi e b.gate a ha (weight b)
  obtain ⟨G,o,hG,g⟩ := F.round_cuts hw bf
  let L := log (Fintype.card I)
  have hL : (d:ℝ) / 2 ≤ L ∧ L ≤ d := by
    unfold L
    rw [hi, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have lx : 1 / 2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have uy : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [div_eq_mul_one_div]
    exact ⟨mul_le_mul_of_nonneg_left lx (by positivity), mul_le_of_le_one_right (by positivity) uy⟩
  have ls := Real.sq_sqrt ((show 0 ≤ (d:ℝ)/2 by positivity).trans hL.1)
  refine ⟨P,pp,_,G,
    ⟨hdi,by rw [hi]; positivity,pp,n,F,w,hw,bf,t,o⟩,?_,?_,?_⟩
  · let x := 2 * (c⁻¹ * √L)
    have h0 : ((⌊x⌋₊:ℝ))^2 ≤ B * (d:ℝ) := calc
      _ ≤ x^2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by unfold x; positivity)) _
      _ = (4/c^2) * L := by unfold x; rw [mul_pow, mul_pow, ls]; ring
      _ ≤ B * (d:ℝ) := by
        have h1 : 4/c^2 ≤ B := (div_le_iff₀ (by positivity)).mpr ((by norm_num : (4:ℝ) ≤ 8).trans b₄)
        exact mul_le_mul h1 hL.2 (ls ▸ sq_nonneg _) (by positivity)
    exact_mod_cast h0
  · intro j
    refine hG _ _ (l j) _ ?_
    unfold a
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b₃ (by positivity))
    linarith only [show 0 ≤ c⁻¹ * b.cost j by positivity]
  · have h1 : c^2 * ((d:ℝ)/2) ≤ 2 * G.switchRms^2 + 2 := by
      have htx : (c * √L)^2 ≤ _ := (pow_le_pow_left₀ (by positivity) t 2).trans g
      rw [mul_pow, ls] at htx
      exact (mul_le_mul_of_nonneg_left hL.1 (sq_nonneg _)).trans htx
    linarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ B by positivity),
      mul_le_mul_of_nonneg_right b₄ (show (0:ℝ) ≤ d by positivity),
      (show (B:ℝ) ≤ d by exact_mod_cast hd)]

theorem toSeedBounded (c : ℝ) (hc : 0 < c) (d₀ : ℕ) :
    ∃ B : ℕ, ∀ (A : Ac) [Abel A] [Measured A] [QLinear A],
      NeutralSeed A c d₀ → SeedBounded A B := by
  obtain ⟨B,h₀,s⟩ := toBound c hc d₀
  refine ⟨B, fun A _ _ _ h d hd I _ hi b => ?_⟩
  obtain ⟨P,p,n,F,-,t⟩ := s _ A h d (h₀.trans hd) hd I hi b
  exact ⟨P,p,n,F,t⟩

theorem toSeedEventually (c : ℝ) (hc : 0 < c) :
    ∃ B : ℕ, ∀ d₀ (A : Ac) [Abel A] [Measured A] [QLinear A],
      NeutralSeed A c d₀ → SeedEventually A B := by
  obtain ⟨B,-,s⟩ := toBound c hc 0
  refine ⟨B, fun d₀ A _ _ _ h => ⟨max d₀ B, ?_⟩⟩
  intro d hd I _ hi b
  obtain ⟨P,p,n,F,-,-,t⟩ := s _ A h d (le_of_max_le_left hd) (le_of_max_le_right hd) I hi b
  exact ⟨P,p,n,F,t⟩


theorem toSeedOrigin (c : ℝ) (hc : 0 < c) :
    ∃ B : ℕ, ∀ d₀ (A : Ac) [Abel A] [Measured A] [QLinear A],
      NeutralSeed A c d₀ → SeedMarked B (Origin A c d₀) := by
  obtain ⟨B,-,s⟩ := toBound c hc 0
  refine ⟨B, fun d₀ A _ _ _ h => ⟨max d₀ B, ?_⟩⟩
  intro d hd I _ hi b
  obtain ⟨P,p,n,F,o,-,t⟩ := s _ A h d (le_of_max_le_left hd) (le_of_max_le_right hd) I hi b
  exact ⟨P,p,n,F,o,t⟩

end OAI.NumberTheory.Langlands.NeutralSeed
