module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Ideal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally Leaf

structure Amount (M : ℝ) (t : Finset ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop where
  pos : 0 < m
  low : f 0 = m
  high : ∀ i ∈ t, 2 * exp (-i/10) ≤ f i ∧ f i ≤ 1
  total : (∑ i ∈ insert 0 t, f i) ≤ M

def spinner (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Prob Bool where
  avg f := p*f true + (1-p)*f false
  avg_const _ := by cash
  avg_add _ _ := by cash
  mul_avg _ _ := by cash
  avg_mono h := by cash [hp.1,hp.2,h true,h false]

def gain (i : ℝ) (n : ℕ) := n / exp (i/2)

lemma interpolate_one {i a : ℝ} (hi : 0 < i) (ha : 2 * exp (-i/10) ≤ a ∧ a ≤ 1) :
    ∃ (n : Bool → ℕ) (p : Prob Bool),
      (∀ b, Dyad i (n b)) ∧ (∀ b, gain i (n b) ≤ 2*a) ∧
      p.avg (fun b => gain i (n b)) = a := by
  have ep := exp_pos (i/2)
  have lo : 1 ≤ exp (0.4*i) := one_le_exp_iff.mpr (by cash)
  have bound : 2 * exp (0.4*i) ≤ a * exp (i/2) := by
    rw [show 0.4*i = -i/10+i/2 by cash,exp_add]
    cash
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show 1 ≤ a * exp (i/2) by cash)
    (show (1:ℝ) < 2 by cash)
  let p := a * exp (i/2) / 2^k - 1
  have hp : p ∈ Set.Icc 0 1 := ⟨by cash,by cash⟩
  refine ⟨fun b => 2 ^ (k + b.toNat), spinner p hp, ?_, ?_, ?_⟩
  · intro b
    refine ⟨⟨_,rfl⟩,?_,?_⟩ <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> push_cast <;> cash
  · intro b
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,gain] <;> push_cast <;> cash
  · simp only [spinner,Bool.toNat_false,Bool.toNat_true,gain]
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff ep.ne']
    cash only

variable {M L : ℝ} {t : Finset ℝ} {m : ℕ} {f : ℝ → ℝ}

def chooseStock (n : ℝ → Bool → ℕ) (x : ℝ → Bool) (i : ℝ) := n i (x i)

lemma interpolation (g : Gaps L t) (h : Amount M t m f) :
    ∃ (n : ℝ → Bool → ℕ) (p : ℝ → Prob Bool),
    (∀ i ∈ insert 0 t, (p i).avg (fun b => gain i (n i b)) = f i) ∧
    (∀ i ∉ t, ∀ b, n i b = m) ∧
    ∀ x : ℝ → Bool,
      Stock (2*M) t (chooseStock n x) ∧
      energyFee t (amp (chooseStock n x)) ≤ 4 * energyFee t f := by
  have sel (i : ℝ) :
      ∃ (n : Bool → ℕ) (p : Prob Bool),
        (i ∈ insert 0 t → p.avg (fun b => gain i (n b)) = f i) ∧
        (i ∉ t → ∀ b, n b = m) ∧
        (i ∈ t → ∀ b, Dyad i (n b)) ∧
        (i ∈ insert 0 t → ∀ b, gain i (n b) ≤ 2 * f i) := by
    by_cases hi : i ∈ t
    · obtain ⟨n,p,h1,h2,h3⟩ := interpolate_one (g.pos i hi) (h.high i hi)
      exact ⟨n,p,fun _ => h3,fun k => (k hi).elim,fun _ => h1,fun _ => h2⟩

    · refine ⟨fun _ => m, spinner 0 ⟨le_rfl,zero_le_one⟩,?_,fun _ _ => rfl,
        fun k => (hi k).elim,?_⟩
      · intro i0
        rw [(Finset.mem_insert.mp i0).resolve_right hi]
        simp [gain,h.low]
      · intro i0 b
        rw [(Finset.mem_insert.mp i0).resolve_right hi,h.low,gain,zero_div,exp_zero,div_one]
        cash
  choose n p avg low high small using sel
  refine ⟨n,p,avg,low,?_⟩
  intro x
  have fb (i) (hi : i ∈ insert 0 t) : amp (chooseStock n x) i ≤ 2 * f i := small i hi _
  refine ⟨⟨?_, fun i hi => high i hi _, ?_⟩, ?_⟩
  · rw [chooseStock,low 0 g.no]; exact h.pos
  · apply le_trans _ (mul_le_mul_of_nonneg_left h.total zero_le_two)
    focus_sum +ae
    exact fb
  · unfold energyFee
    focus_sum +ae
    intro i hi
    cash [fb i (Finset.mem_insert_of_mem hi),amp_nn (chooseStock n x) i,g.pos i hi,
      (2*f i)^2 - amp (chooseStock n x) i ^ 2]

variable {n : ℝ → Bool → ℕ}

lemma uniform_stock (low : ∀ i ∉ t, ∀ b, n i b = m)
    (P : (ℝ → ℕ) → ℝ → Prop)
    (h : ∀ x : ℝ → Bool, ∀ᶠ w in atTop, P (chooseStock n x) w) :
    ∀ᶠ w in atTop, ∀ x : ℝ → Bool, P (chooseStock n x) w := by
  let extd (b : t → Bool) (i : ℝ) := if hi : i ∈ t then b ⟨i,hi⟩ else false
  have all : ∀ᶠ w in atTop, ∀ b, P (chooseStock n (extd b)) w :=
    eventually_all.mpr fun b => h _
  filter_upwards [all] with w a x
  have eq : chooseStock n x = chooseStock n (extd (fun i => x i)) := by
    funext i
    by_cases hi : i ∈ t
    · simp [chooseStock,extd,hi]
    · simp [chooseStock,low i hi]
  rw [eq]
  exact a (fun i => x i)

lemma pay_interp {p : ℝ → Prob Bool} (avg : ∀ i ∈ insert 0 t, (p i).avg (fun b => gain i (n i b)) = f i)
    (r : ℝ → ℝ → ℝ) (c : ℝ)
    (h : ∀ x : ℝ → Bool, c ≤ payPairs t (amp (chooseStock n x)) r) :
    c ≤ payPairs t f r := by
  refine (mix_pairs _ p (fun i j b d => gain i (n i b) * gain j (n j d) * r i j) h).trans_eq ?_
  unfold payPairs
  focus_sum +ae
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  simp only [← Prob.avg_mul, ← Prob.mul_avg, avg i hi, avg j hj]

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  {S : Scene}

/-- Two-color spectral inequality. -/
def Fade (P : Setup F S) (ι : K →+* F) :=
  ∀ D M η : ℝ, 10 ≤ D → 0 ≤ M → 0 < η →
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t m f}, Gaps L t → ReadyRH K t → Amount M t m f →
      ∀ᶠ w in atTop, Tested P ι D C η t m f w

variable {P : Setup F S} {ι : K →+* F}

theorem fade [IsGalois ℚ K] [Laws P] [Harvest P] [Rebates P] [Spectrum.WAPI]
    (h : Coarse P ι) : Fade P ι := by
  intro D M η hd hm he
  obtain ⟨C,L,hc,hl,H⟩ := ideal_master h D (2*M) η hd (by cash) he
  refine ⟨4*C,L,by cash,hl,?_⟩
  intro t m f g r a
  obtain ⟨n,p,avg,low,s⟩ := interpolation g a
  filter_upwards [uniform_stock low (fun k => Tested P ι D C η t (k 0) (amp k))
    (fun x => H g r (s x).1)] with w hs A shelf z cube tag b hue
  rw [add_right_comm,← neg_le_iff_add_nonneg']
  apply pay_interp avg
  intro x
  specialize hs x
  rw [show chooseStock n x 0 = m from low 0 g.no _] at hs
  specialize hs A shelf z cube tag b hue
  cash [(s x).2,dev_ge w z]

end OAI.NumberTheory.RankCircuits.DES
