module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Sectors

/-!
# Tensor products and (direct) sums of scored tensors

* Multiplicativity on tensor products: `rate_pi`, `rate_mul`.
* QuasiAdditive-norm bound for sums: `rate_sum_sharp`.
* Sharp equality in case of direct sums: `rate_direct`.

All require additive scores (`IsScore`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Products -/

section Product
variable (v : Profile)
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {u : ∀ i, A i → ℝ}

lemma rate_pi (T : ∀ i, A i → ℂ) (h : ∀ i, IsScore (D i) (u i)) :
    rate v (Layout.pi D) (tpi T) (fun x => ∑ i, u i (x i)) =
      ∏ i, rate v (D i) (T i) (u i) := by
  refine le_antisymm ?_ (le_rate_pi ..)
  refine rate_le_of_tickets (Finset.prod_nonneg (fun i _ => rate_nonneg ..))
    (Σ i, Keys (D i)) fun n _ => ?_
  let e := Equiv.piComm (fun (_ : Fin n) (i : I) => A i)
  let w (q : ∀ i, Sector (D i) n) := tpi fun i => piece (q i) (T i)
  refine ⟨_, inferInstance, fun q x => w q (e x), ?_, ?_, ?_⟩
  · exact (bits_congr (Equiv.piCurry (fun _ _ => Fin (n+1))).symm).le
  · funext x
    rw [Finset.sum_apply]
    refine (Fintype.prod_sum (fun i (q : Sector (D i) n) => piece q (T i) (e x i))).symm.trans ?_
    apply Eq.trans (b := ∏ i, tpow (T i) n (e x i)) _ Finset.prod_comm
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.sum_apply]
    exact congrFun (sum_piece (D i) (T i) n) (e x i)
  · intro q
    refine ⟨∑ i, total (u i) n (sample (q i)), fun x hx => ?_, ?_⟩
    · unfold total
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl (fun i hi =>
        total_piece (h i) (Finset.prod_ne_zero_iff.mp hx i hi))).le
    · have he : ((Layout.pi D).pow n).Local (Layout.pi fun i => (D i).pow n) e :=
        fun _ _ _ hx i j => hx j i
      beta_reduce
      rw [v.equiv (T := w q) e he (fun _ => rfl)]
      unfold w
      rw [v.prod, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
        (fun i _ => piece_le v (h i) (q i) (T i))

end Product

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {L : Layout Plane X} {s : X → ℝ}

lemma rate_mul (v : Profile) {M : Layout Plane Y} {t : Y → ℝ} (T : X → ℂ) (U : Y → ℂ)
    (hs : IsScore L s) (ht : IsScore M t) :
    rate v (L.prod M) (tmul T U) (fun z => s z.1 + t z.2) =
      rate v L T s * rate v M U t := by
  -- As Flat.Profile.mul
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let w (i : Bool) : A i → ℂ := Bool.rec U T i
  let u (i : Bool) : A i → ℝ := Bool.rec t s i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  have hu : ∀ i, IsScore (l i) (u i) := Bool.rec ht hs
  rw [← rate_equiv v e (M := Layout.pi l) (U := tpi w) (t := fun x => ∑ i, u i (x i)),
    rate_pi v w hu, Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
  · intro; rw [Fintype.sum_bool]; rfl

/-! ### Sums -/

variable {I : Type} [Fintype I] {v : Profile} {B : Finset Plane}

lemma rate_sum (hs : IsScore L s) (hL : L.supp ⊆ B) (T : I → X → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, rate v L (T i) s ≤ b) :
    rate v L (∑ i, T i) s ≤ b * 2 ^ (v.overhead B * bits I) := by
  apply sum_words hL T hb
  intro n f
  refine (rate_pi v (fun i => T (f i)) (fun _ => hs)).trans_le ?_
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ => rate_nonneg ..) (fun i _ => h (f i))

lemma rate_sum_exists [Nonempty I] (v : Profile) (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) :
    ∃ i, rate v L (∑ i, T i) s ≤ rate v L (T i) s * 2 ^ (v.overhead B * bits I) := by
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => rate v L (T j) s)
  exact ⟨i, rate_sum hs hL T (rate_nonneg ..) hi⟩

private lemma word_identity (v : Profile) (hs : IsScore L s)
    (T : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, rate v L (T i) s ^ p)^n =
      ∑ f : Fin n → I, rate v (L.pow n) (Profile.word T f) (total s n) ^ p := by
  calc
    _ = ∏ _j : Fin n, ∑ i, rate v L (T i) s ^ p := by simp
    _ = _ := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Real.finsetProd_rpow _ _ (fun _ _ => rate_nonneg ..),
        ← rate_pi v (fun j => T (f j)) (fun _ => hs)]

open Filter Topology

/-- QuasiAdditive-norm sum bound. -/
theorem rate_sum_sharp (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hd : 0 < v.overhead B) :
    rate v L (∑ i, T i) s ^ (v.overhead B)⁻¹ ≤
      ∑ i, rate v L (T i) s ^ (v.overhead B)⁻¹ := by
  obtain ⟨a, ha, hb⟩ := rate_limit v L (∑ i, T i) s
  apply le_of_tendsto (ha.rpow_const (.inr (inv_nonneg.mpr hd.le)))
  refine Eventually.of_forall fun k => ?_
  obtain ⟨hk,n,hn,M,c,hM,hc,he⟩ := hb k
  refine le_of_pow_le_pow_left₀ hn.ne'
    (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (rate_nonneg ..) _)) ?_
  rw [Real.rpow_pow_comm hk, he, Profile.pow_words, Finset.sum_mul,
    Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le, word_identity v hs]
  apply le_trans (mul_le_mul_of_nonneg_right
    (v.sum_le ((L.supp_pow n).trans hL) _ hd) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [← Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
    (mask_le_rate _ _ _ _ hM hc) (inv_nonneg.mpr hd.le)

/-- Bound per sector in a direct sum: the power-sum of rates of the
summands masked to a single score can be paid by the rate of the sum. -/
private lemma block_sector_bound (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hd : 0 < v.overhead B)
    (hT : Profile.Block B L T)
    (m : X → ℂ) (hm : L.Pure m) (c : ℝ) (hc : ∀ x, m x ≠ 0 → s x = c) :
    ∑ i, rate v L (T i * m) s ^ (v.overhead B)⁻¹ ≤
      rate v L (∑ i, T i) s ^ (v.overhead B)⁻¹ := by
  have hne : B.Nonempty := by
    by_contra hn
    exact hd.ne' (v.overhead_subsingleton (by simp [Finset.not_nonempty_iff_eq_empty.mp hn]))
  have hT' : Profile.Block B L (fun i => T i * m) := fun a ha i j x y e hx hy =>
    hT a ha i j x y e (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)
  apply le_trans _ (Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
    (mask_le_rate _ _ _ _ hm (fun x hx => (hc x hx).ge)) (inv_nonneg.mpr hd.le))
  rw [Finset.sum_mul, Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le,
    v.direct hT' hne hL hd, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.mul_rpow (v.nonneg ..) (Real.exp_pos _).le]
  exact Real.rpow_le_rpow (rate_nonneg ..)
    (rate_le_of_bound v _ _ _ (fun x hx => (hc x (right_ne_zero_of_mul hx)).le))
    (inv_nonneg.mpr hd.le)

/-- Exact direct-sum formula for scored tensors.

As in Profile.Block, summands must have disjoint supports on each leg.
-/
theorem rate_direct (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hd : 0 < v.overhead B)
    (hT : Profile.Block B L T) :
    rate v L (∑ i, T i) s ^ (v.overhead B)⁻¹ =
      ∑ i, rate v L (T i) s ^ (v.overhead B)⁻¹ := by
  refine le_antisymm (rate_sum_sharp hs hL T hd) ?_
  apply Profile.le_of_slow (Keys L) (Real.rpow_nonneg (rate_nonneg ..) _) zero_le_one
  intro n
  rw [word_identity v hs, Real.rpow_pow_comm (rate_nonneg ..), ← rate_pow, Profile.pow_words]
  let W := Profile.word (n := n) T
  have hW : Profile.Block B (L.pow n) W := by
    intro a ha f g x y e hx hy
    exact funext fun j => hT a ha _ _ _ _ (e j)
      (Finset.prod_ne_zero_iff.mp hx j (Finset.mem_univ _))
      (Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ _))
  have hLn := (L.supp_pow n).trans hL
  calc
    _ ≤ ∑ f, ∑ q : Sector L n,
        rate v (L.pow n) (W f * mask ℂ q) (total s n) ^ (v.overhead B)⁻¹ := by
          refine Finset.sum_le_sum fun f _ => ?_
          simpa only [sum_mask] using!
            rate_sum_sharp (hs.pow n) hLn (fun q : Sector L n => W f * mask ℂ q) hd
    _ ≤ ∑ _ : Sector L n, rate v (L.pow n) (∑ f, W f) (total s n) ^ (v.overhead B)⁻¹ := by
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum fun q _ =>
            block_sector_bound hLn W hd hW _ (mask_pure ℂ q) _
              (fun _ hx => total_mask hs hx)
    _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, one_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (card_le_rpow_bits _) (Real.rpow_nonneg (rate_nonneg ..) _)

/-! ### Logarithmic versions -/

lemma fee_pi (v : Profile)
    {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {u : ∀ i, A i → ℝ}
    (h : ∀ i, IsScore (D i) (u i)) {T : ∀ i, A i → ℂ} (hne : ∀ i, T i ≠ 0) :
    fee v (Layout.pi D) (tpi T) (fun x => ∑ i, u i (x i)) =
      ∑ i, fee v (D i) (T i) (u i) := by
  rw [fee, rate_pi _ _ h]
  exact Real.log_prod (fun i _ => (rate_pos _ _ _ (hne i)).ne')

lemma fee_mul (v : Profile) {M : Layout Plane Y} {t : Y → ℝ}
    (hs : IsScore L s) (ht : IsScore M t)
    {T : X → ℂ} {U : Y → ℂ} (hT : T ≠ 0) (hU : U ≠ 0) :
    fee v (L.prod M) (tmul T U) (fun z => s z.1 + t z.2) =
      fee v L T s + fee v M U t := by
  rw [fee, rate_mul _ _ _ hs ht]
  exact Real.log_mul (rate_pos _ _ _ hT).ne' (rate_pos _ _ _ hU).ne'

lemma fee_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    fee v (L.pow n) (tpow T n) (total s n) = n * fee v L T s := by
  rw [fee, rate_pow, Real.log_pow, fee]

lemma fee_sum (hs : IsScore L s) (hL : L.supp ⊆ B)
    (T : I → X → ℂ) (hne : (∑ i, T i) ≠ 0)
    {b : ℝ} (h : ∀ i, T i ≠ 0 → fee v L (T i) s ≤ b) :
    fee v L (∑ i, T i) s ≤ b + v.overhead B * Real.log (Fintype.card I) := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hne, Real.exp_add]
  have he : Real.exp (v.overhead B * Real.log (Fintype.card I)) =
      2 ^ (v.overhead B * bits I) := by
    rw [Real.rpow_def_of_pos (by norm_num), bits]
    congr 1
    rw [Nat.card_eq_fintype_card, Real.logb]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [he]
  refine rate_sum hs hL T (Real.exp_pos _).le (fun i => ?_)
  by_cases hi : T i = 0
  · rw [hi, rate_zero]; positivity
  rw [← exp_fee _ _ _ hi, Real.exp_le_exp]
  exact h i hi

lemma fee_add (hs : IsScore L s) (hL : L.supp ⊆ B)
    {T U : X → ℂ} (hne : T + U ≠ 0) {b : ℝ}
    (hT : T ≠ 0 → fee v L T s ≤ b) (hU : U ≠ 0 → fee v L U s ≤ b) :
    fee v L (T + U) s ≤ b + v.overhead B * Real.log 2 := by
  simpa using fee_sum hs hL (fun i : Bool => cond i T U)
    (by simpa using hne) (v := v) (b := b) (Bool.rec hU hT)

lemma rate_div_fee (v : Profile) (L : Layout Plane X) {T : X → ℂ} (hT : T ≠ 0)
    (s) (d : ℝ) :
    rate v L T s ^ d⁻¹ = Real.exp (fee v L T s / d) := by
  rw [Real.rpow_def_of_pos (rate_pos _ _ _ hT), fee, div_eq_mul_inv]

lemma fee_sum_sharp (hs : IsScore L s) (hL : L.supp ⊆ B)
    {T : I → X → ℂ} (hd : 0 < v.overhead B) (hne : (∑ i, T i) ≠ 0)
    {b : I → ℝ} (h : ∀ i, T i ≠ 0 → fee v L (T i) s ≤ b i) :
    fee v L (∑ i, T i) s ≤
      v.overhead B * Real.log (∑ i, Real.exp (b i / v.overhead B)) := by
  cases isEmpty_or_nonempty I
  · simp at hne
  rw [mul_comm, ← div_le_iff₀ hd, ← Real.exp_le_exp,
    Real.exp_log (by positivity), ← rate_div_fee _ _ hne]
  refine (rate_sum_sharp hs hL T hd).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : T i = 0
  · rw [hi, rate_zero, Real.zero_rpow (inv_pos.mpr hd).ne']; positivity
  rw [rate_div_fee _ _ hi, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (h i hi) hd.le

lemma fee_direct (hs : IsScore L s) (hL : L.supp ⊆ B)
    {T : I → X → ℂ} (hd : 0 < v.overhead B)
    (hT : Profile.Block B L T) (hne : ∀ i, T i ≠ 0) :
    fee v L (∑ i, T i) s =
      v.overhead B * Real.log (∑ i, Real.exp (fee v L (T i) s / v.overhead B)) := by
  simp_rw [← rate_div_fee _ _ (hne _)]
  rw [← rate_direct hs hL T hd hT]
  by_cases h : (∑ i, T i) = 0
  · rw [h, fee_zero, rate_zero, Real.zero_rpow (inv_pos.mpr hd).ne', Real.log_zero, mul_zero]
  rw [rate_div_fee _ _ h, Real.log_exp, mul_div_cancel₀ _ hd.ne']

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
