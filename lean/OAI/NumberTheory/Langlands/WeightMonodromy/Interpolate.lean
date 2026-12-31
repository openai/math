module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers
import OAI.NumberTheory.Langlands.LocalFieldBase

/-!
Interpolation on a short orbit of an operator close to 1.
Values tiny on sufficiently many samples imply small everywhere on the orbit;
no spacing condition other than distinct indices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interpolate

open IsUltrametricDist
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]


def Small (ε : ℝ) : ℕ → (ℕ → K) → Prop
| 0, f => ∀ x, ‖f x‖ ≤ ε
| d+1, f => ∀ a, ∃ g, Small ε d g ∧ ∀ x, f x = f a + (x-a : K) * g x

variable {d : ℕ} {ε : ℝ} {f g : ℕ → K}

lemma Small.add (hf : Small ε d f) (hg : Small ε d g) :
    Small ε d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    rw [Small] at *
    intro x
    exact (norm_add_le_max ..).trans (max_le (hf x) (hg x))
  | succ d ih =>
    rw [Small] at hf hg ⊢
    intro a
    obtain ⟨_,hf',ef⟩ := hf a
    obtain ⟨_,hg',eg⟩ := hg a
    refine ⟨_, ih hf' hg', fun x => ?_⟩
    rw [ef x, eg x]
    ring

omit [IsUltrametricDist K] in
lemma small_zero (h : 0 ≤ ε) : Small ε d (fun _ => (0 : K)) := by
  induction d with
  | zero => simpa [Small]
  | succ d ih =>
    rw [Small]
    exact fun _ => ⟨_, ih, by simp⟩

lemma close (a b : ℕ) : ‖(a-b : K)‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le (norm_natCast_le_one K _) (norm_natCast_le_one K _)

omit [IsUltrametricDist K] in
lemma cast_desc (x j : ℕ) :
    (x.descFactorial (j+1) : K) = (x-j : K) * x.descFactorial j := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt j x with h | h
  · rw [Nat.cast_sub h]
  · simp [Nat.descFactorial_of_lt h]

lemma small_desc (hε : 0 ≤ ε) (j : ℕ) (c : K) (h : d ≤ j → ‖c‖ ≤ ε) :
    Small ε d (fun x => c * x.descFactorial j) := by
  induction j generalizing d c
  all_goals
    cases d
    · rw [Small]; intro x; rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K _)).trans
        (h (Nat.zero_le _))
    rw [Small]; intro a
  · exact ⟨_, small_zero hε, by simp⟩
  · rename_i j ih d
    have c₁ := ih (d := d) c (fun hd => h (Nat.succ_le_succ hd))
    have c₂ := ih (d := d+1) (c*(a-j : K)) (by
      intro hd
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (close ..)).trans (h (by omega)))
    rw [Small] at c₂
    obtain ⟨q,hq,e⟩ := c₂ a
    refine ⟨_, c₁.add hq, fun x => ?_⟩
    rw [cast_desc,cast_desc]
    linear_combination e x

variable [LocalFld K]

lemma val (m : ℕ) (hm : 0 < m) :
    ‖(m : K)‖ = (((resChar K).val : ℝ) ^ padicValNat (resChar K).val m)⁻¹ := by
  have : Fact (resChar K).val.Prime := ⟨(resChar K).property⟩
  rw [norm_natCast_eq_padic K (norm_resChar K), Padic.norm_eq_zpow_neg_valuation,
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
  exact_mod_cast hm.ne'

lemma apart {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hne : a ≠ b) :
    1 ≤ ‖(a-b : K)‖ * M := by
  wlog h : b < a generalizing a b
  · rw [norm_sub_rev]
    exact this hb ha hne.symm (by omega)
  rw [← Nat.cast_sub h.le, val _ (by omega)]
  have p := (resChar K).property.pos
  rw [le_inv_mul_iff₀ (by positivity), mul_one]
  exact_mod_cast (Nat.le_of_dvd (show 0 < a-b by omega)
    (pow_padicValNat_dvd (p := (resChar K).val))).trans (show a-b ≤ M by omega)

lemma Small.est {δ : ℝ} {M : ℕ} (hm : 0 < M) (hδ : 0 ≤ δ)
    (hf : Small ε d f) (s : Finset ℕ) (hs : d ≤ s.card)
    (h : ∀ a ∈ s, a ≤ M ∧ ‖f a‖ ≤ δ)
    (x : ℕ) : ‖f x‖ ≤ max ε (δ * M ^ d) := by
  induction d generalizing δ f s with
  | zero =>
    rw [Small] at hf
    exact (hf x).trans (le_max_left ..)
  | succ d ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    rw [Small] at hf
    obtain ⟨g,hg,e⟩ := hf a
    have hrec := ih (δ := δ*M) (by positivity) hg (s.erase a)
      (by rw [Finset.card_erase_of_mem ha]; omega) (by
        intro b hb
        obtain ⟨hne,hb⟩ := Finset.mem_erase.mp hb
        refine ⟨(h b hb).1, ?_⟩
        calc
         _ ≤ ‖g b‖ * (‖(b-a : K)‖ * M) :=
           le_mul_of_one_le_right (norm_nonneg _) (apart (h b hb).1 (h a ha).1 hne)
         _ = ‖f b + -f a‖ * M := by
           rw [e b, add_comm (f a), add_assoc, add_neg_cancel, add_zero, norm_mul]; ring
         _ ≤ _ := by
           gcongr
           exact (norm_add_le_max ..).trans (by rw [norm_neg]; exact max_le (h b hb).2 (h a ha).2))
    rw [e x]
    apply (norm_add_le_max ..).trans
    apply max_le
    · apply le_max_of_le_right
      exact (h a ha).2.trans (le_mul_of_one_le_right hδ (one_le_pow₀ (by exact_mod_cast hm)))
    · rw [norm_mul, pow_succ', ← mul_assoc]
      exact (mul_le_of_le_one_left (norm_nonneg _) (close ..)).trans hrec

variable {V : Type} [NormedAddCommGroup V] [Module K V]

public theorem orbit (T : Module.End K V) (L : V →ₗ[K] K) (v : V)
    (hv : ‖v‖ ≤ 1) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (hT : ∀ x, ‖T x - x‖ ≤ ‖x‖ / ((resChar K).val : ℝ)^2)
    {M : ℕ} (hm : 0 < M) {δ : ℝ} (hδ : 0 ≤ δ) (d : ℕ)
    (s : Finset ℕ) (hs : d ≤ s.card)
    (h : ∀ a ∈ s, a ≤ M ∧ ‖L ((T^a) v)‖ ≤ δ) :
    ‖L (T v)‖ ≤ max ((((resChar K).val : ℝ) ^ d)⁻¹) (δ * M ^ d) := by
  let p := (resChar K).val
  let : Fact p.Prime := ⟨(resChar K).property⟩
  have hp : (1:ℝ) < p := by exact_mod_cast (resChar K).property.one_lt
  let A := T - 1
  let c j := L ((A^j) v) / (Nat.factorial j : K)
  have hc (j) : ‖c j‖ ≤ (((p : ℝ)^j))⁻¹ := by
    have hA (i : ℕ) : ‖(A^i) v‖ ≤ (((p : ℝ)^2)^i)⁻¹ := by
      induction i with
      | zero => simpa
      | succ i hi =>
        rw [pow_succ', pow_succ, mul_inv, ← div_eq_mul_inv]
        exact (hT _).trans (div_le_div_of_nonneg_right hi (by positivity))
    unfold c
    rw [norm_div, val _ (Nat.factorial_pos _), div_inv_eq_mul]
    calc
     _ ≤ (((p : ℝ)^2)^j)⁻¹ * (p : ℝ)^j := mul_le_mul ((hL _).trans (hA _))
       (pow_le_pow_right₀ hp.le (padicValNat_factorial_le p j)) (by positivity) (by positivity)
     _ = _ := by rw [pow_right_comm, sq]; field_simp
  let f x := ∑ j ∈ Finset.range (M+1), c j * (Nat.descFactorial x j : K)
  have hf : Small (((p : ℝ)^d)⁻¹) d f := by
    unfold f
    generalize M+1 = m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact small_zero (by positivity)
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (small_desc (by positivity) _ _ (fun hd =>
        (hc _).trans (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ hp.le hd))))
  have eqn x (hx : x ≤ M) : L ((T^x) v) = f x := by
    have he : T = A + 1 := (sub_add_cancel ..).symm
    rw [he, (Commute.one_right A).add_pow, LinearMap.sum_apply, map_sum]
    unfold f
    rw [← Finset.sum_subset (s₁ := Finset.range (x+1)) (s₂ := Finset.range (M+1))
      (Finset.range_mono (by omega))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j.factorial : K) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, one_pow, mul_one,
        ← nsmul_eq_mul', LinearMap.smul_apply, map_nsmul, nsmul_eq_mul]
      unfold c
      field_simp
    · intro j _ hj
      rw [Finset.mem_range] at hj
      simp [Nat.descFactorial_of_lt (show x < j by omega)]
  rw [← pow_one T, eqn 1 hm]
  exact hf.est hm hδ s hs (fun a ha => ⟨(h a ha).1, by rw [← eqn a (h a ha).1]; exact (h a ha).2⟩) _

open Finset
variable {G : Type*} [Fintype G] {ι : Type*} [Fintype ι]

public theorem returns (s : Finset G) (τ : ι → Equiv.Perm G) (d M : ℕ)
    (h : Fintype.card G * d * Fintype.card ι < M * s.card) :
    ∃ x ∈ s, ∀ i, ∃ t : Finset ℕ, d ≤ t.card ∧
      ∀ a ∈ t, a ≤ M ∧ ((τ i)^a) x ∈ s := by
  classical
  let t i x := (range M).filter fun a => ((τ i)^a) x ∈ s
  let bad i x := x ∈ s ∧ (t i x).card < d
  let B i x := if bad i x then 1 else (0 : ℕ)
  have cost (i) : M * (∑ x, B i x) ≤ Fintype.card G * d := by
    have win (x) : (∑ a ∈ range M, B i (((τ i)^a) x)) ≤ d := by
      unfold B
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      let H := (range M).filter fun a => bad i (((τ i)^a) x)
      change H.card ≤ d
      rcases H.eq_empty_or_nonempty with he | hn
      · simp [he]
      let b := H.min' hn
      have hb := (mem_filter.mp (H.min'_mem hn)).2
      apply le_trans _ hb.2.le
      apply card_le_card_of_injOn (fun a => a-b)
      · intro a ha
        have hba := H.min'_le a ha
        obtain ⟨ha,hbad⟩ := mem_filter.mp ha
        rw [mem_range] at ha
        refine mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le ..).trans_lt ha), ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hba]
        exact hbad.1
      · intro a ha c hc he
        change a-b = c-b at he
        have := H.min'_le a ha
        have := H.min'_le c hc
        omega
    calc
     _ = ∑ a ∈ range M, ∑ x, B i (((τ i)^a) x) := by simp [Equiv.sum_comp _ (B i)]
     _ ≤ _ := by rw [sum_comm]; simpa using sum_le_sum (s := univ) (fun x _ => win x)
  have : ∃ x ∈ s, ∀ i, ¬bad i x := by
    by_contra! he
    apply h.not_ge
    calc
     _ ≤ M * (∑ x ∈ s, ∑ i, B i x) := by
       gcongr
       rw [card_eq_sum_ones]
       refine sum_le_sum fun x hx => ?_
       obtain ⟨i,hi⟩ := he x hx
       exact (show 1 ≤ B i x from by simp [B,hi]).trans
         (single_le_sum (f := fun i => B i x) (by intros; omega) (mem_univ i))
     _ ≤ M * (∑ x, ∑ i, B i x) := by gcongr; exact subset_univ _
     _ ≤ _ := by
       rw [sum_comm, mul_sum, mul_comm (_ * d)]
       simpa using sum_le_sum (s := univ) (fun i _ => cost i)
  obtain ⟨x,hx,hg⟩ := this
  refine ⟨x,hx,fun i => ⟨t i x, le_of_not_gt (fun h => hg i ⟨hx,h⟩), ?_⟩⟩
  intro a ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  exact ⟨(mem_range.mp ha).le, hs⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Interpolate
