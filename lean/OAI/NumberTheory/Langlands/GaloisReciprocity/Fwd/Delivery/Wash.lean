module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Box
import OAI.NumberTheory.Langlands.Score.PairCompare

/-!
# Pairing wash

On narrowing tapes, bill discrepancies go to zero in relative units. For twins,
rectangle probabilities therefore agree asymptotically; fixed marginals let us
conclude for pairings.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open Combinatorics.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {p : Nat.Primes} {a b : ℝ}

private theorem wash_aux {ι : Type*} {l : Filter ι}
    {A : ι → Type} [∀ i, CompleteLattice (A i)] [∀ i, Ranked (A i)] [∀ i, CutOK (A i)]
    {D : ι → Type} [∀ i, CompleteLattice (D i)] [∀ i, Ranked (D i)] [∀ i, CutOK (D i)]
    {F G : ∀ i, Score2 (A i)} {F' G' : ∀ i, Score2 (D i)}
    {z z' : Measure ℝ}
    (e : ∀ i, rk (⊤ : A i) = 1)
    (e' : ∀ i, rk (⊤ : D i) = 1)
    (h : ∀ i, (F i).law = z ∧ (G i).law = z')
    (h' : ∀ i, (F' i).law = z ∧ (G' i).law = z')
    (hr : ∀ s t, Tendsto (fun i => rk ((F i).ge s ⊓ (G i).ge t) -
      rk ((F' i).ge s ⊓ (G' i).ge t)) l (𝓝 0)) :
    Tendsto (fun i => (F i).pair (G i) - (F' i).pair (G' i)) l (𝓝 0) := by
  have t := Score.tendsto_npair_diff (F := F) (G := G) (F' := F') (G' := G')
    (x := z) (y := z') (l := l)
  simp only [Score.nlaw, Score.npair, nrk, e, e', inv_one, ENNReal.ofReal_one, one_smul,
    div_one] at t
  exact t (Eventually.of_forall fun i => ⟨zero_lt_one, h i⟩)
    (Eventually.of_forall fun i => ⟨zero_lt_one, h' i⟩) hr

theorem tendsto_tariff_thin (w : ℕ → ℝ) (B : ℕ → Box L)
    (fit : ∀ n, (B n).mass < w n)
    (band : ∀ n, (B n).band = (B 0).band)
    (slim : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => tariff (w n) (B n) / (B n).mass) atTop (𝓝 0) := by
  have m : Tendsto (fun n => (B n).mass) atTop (𝓝 0) :=
    squeeze_zero (fun n => (B n).mass_pos.le) (fun n => (fit n).le) slim
  have ha : Tendsto (fun n => (B n).age) atTop (𝓝 0) := by
    have h := m.div_const (B 0).band.len
    rw [zero_div] at h
    exact h.congr fun n => by
      rw [Box.mass, band n, mul_div_cancel_right₀ _ (B 0).band.len_pos.ne']
  have h := (slim.add (ha.mul_const (Real.log (2 / (B 0).band.len)))).const_mul
    (B 0).band.lower
  rw [zero_mul, add_zero, mul_zero] at h
  exact h.congr fun n => by
    rw [tariff, band n, mul_assoc, mul_div_cancel_left₀ _ (B n).mass_pos.ne']

lemma Receipt.mono {B : Box L} {w : ℝ} {X V : (t.T w).Cut} {Y : Win t w p a b} {e c e' c'}
    (h : Receipt t w B p a b X Y V e c) (hab : a < b) (he : e ≤ e') (hc : c ≤ c') :
    Receipt t w B p a b X Y V e' c' where
  inside := h.inside
  generic := h.generic.trans he
  paid := le_trans h.paid (by exact_mod_cast hc)
  wet := h.wet.trans (add_le_add (mul_le_mul_of_nonneg_left he (sub_pos.mpr hab).le) hc)

section

variable {w : ℕ → ℝ} {B : ℕ → Box L}

/-- Asymptotically free at a fixed window. -/
def Fading (t : ETape P L) (w : ℕ → ℝ) (B : ℕ → Box L) (p : Nat.Primes) (a b : ℝ)
    (g : ∀ n, (t.T (w n)).Cut) (l : ∀ n, Win t (w n) p a b) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ V, Receipt t (w n) (B n) p a b (g n) (l n) V
    (ε * (B n).mass) (ε * ((b-a)*(B n).mass))

lemma Bill.fading {g : Dry t} {l : Wet t} (hg : Bill t U g l) (hp : p ∈ U) (hab : a < b)
    (fit : ∀ n, (B n).mass < w n)
    (tar : Tendsto (fun n => tariff (w n) (B n) / (B n).mass) atTop (𝓝 0)) :
    Fading t w B p a b (fun n => g (w n) (B n)) (fun n => l (w n) (B n) p a b) := by
  intro ε he
  obtain ⟨C,_,hC⟩ := hg ε he
  have h := tar.const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos he (sub_pos.mpr hab)))] with n hn
  obtain ⟨V,hV⟩ := hC (fit n) hp hab
  refine ⟨_, hV.mono hab le_rfl ?_⟩
  rw [← mul_div_assoc] at hn
  rw [← mul_assoc]
  exact ((div_lt_iff₀ (B n).mass_pos).mp hn).le

variable {g g' : ∀ n, (t.T (w n)).Cut} {l l' : ∀ n, Win t (w n) p a b}

lemma Fading.combine (hg : Fading t w B p a b g l) (hg' : Fading t w B p a b g' l')
    (h : t.Valid) (hab : a < b) (fit : ∀ n, (B n).mass < w n) (k) :
    Fading t w B p a b (fun n => mix k (g n) (g' n)) (fun n => mix k (l n) (l' n)) := by
  intro ε he
  have hd : 0 < ε/4 := by positivity
  filter_upwards [hg _ hd, hg' _ hd] with n ⟨V,hV⟩ ⟨W,hW⟩
  have m := (B n).mass_pos
  refine ⟨_, (hV.combine hW h (m.trans (fit n)).le k).mono hab ?_ ?_⟩
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) m.le
  · apply le_of_eq; ring

lemma Fading.rank (hg : Fading t w B p a b g l) (h : t.Valid) (hab : a < b) :
    Tendsto (fun n => rk (l n) / ((b-a)*(B n).mass) - rk (g n) / (B n).mass) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hg (ε/4) (by positivity)] with n ⟨V,hV⟩
  have m := (B n).mass_pos
  have d := sub_pos.mpr hab
  have s := (abs_rk_sub_le_rdist ..).trans (hV.discrepancy h hab.le)
  rw [rk_sp h.places p hab.le] at s
  rw [Real.dist_eq, sub_zero, ← mul_div_mul_left _ (B n).mass d.ne', ← sub_div,
    abs_div, abs_of_pos (mul_pos d m), div_lt_iff₀ (mul_pos d m)]
  exact lt_of_le_of_lt s (by linarith [mul_pos he (mul_pos d m)])

end

theorem Bill.rank_wash (h : t.Valid) {g : Dry t} {l : Wet t}
    (hg : Bill t U g l) (hp : p ∈ U) (hab : a < b)
    (w : ℕ → ℝ) (B : ℕ → Box L)
    (fit : ∀ n, (B n).mass < w n)
    (tar : Tendsto (fun n => tariff (w n) (B n) / (B n).mass) atTop (𝓝 0)) :
    Tendsto (fun n => rk (l (w n) (B n) p a b) / ((b-a) * (B n).mass)
      - rk (g (w n) (B n)) / (B n).mass) atTop (𝓝 0) :=
  (hg.fading hp hab fit tar).rank h hab

variable [R.Full]

theorem wash (h : t.Valid) (hab : a < b) {w : ℕ → ℝ} {B : ℕ → Box L}
    (fit : ∀ n, (B n).mass < w n)
    (x y : ∀ n, Score2 (Cell t (w n) (B n)))
    (x' y' : ∀ n, Score2 (Bay t (w n) (B n) p a b))
    (μ ν : Measure ℝ)
    (dry : ∀ n, (x n).law = μ ∧ (y n).law = ν)
    (wet : ∀ n, (x' n).law = μ ∧ (y' n).law = ν)
    (hx : ∀ s, Fading t w B p a b (fun n => ((x n).ge s).val) (fun n => ((x' n).ge s).val))
    (hy : ∀ s, Fading t w B p a b (fun n => ((y n).ge s).val) (fun n => ((y' n).ge s).val)) :
    Tendsto (fun n => (x' n).pair (y' n) - (x n).pair (y n)) atTop (𝓝 0) := by
  refine wash_aux (F := x') (G := y') (F' := x) (G' := y) ?_ ?_ wet dry ?_
  · intro n
    refine RankUnit.rk_top ?_
    rw [rk_wet_box h (fit n) _ hab.le]
    exact (mul_pos (sub_pos.mpr hab) (mul_pos h.mult_pos (B n).mass_pos)).ne'
  · intro n
    refine RankUnit.rk_top ?_
    rw [rk_box h (fit n)]
    exact (mul_pos h.mult_pos (B n).mass_pos).ne'

  intro s u
  have a := (((hx s).combine (hy u) h hab fit false).rank h hab).div_const t.mult
  rw [zero_div] at a
  refine a.congr fun n => ?_
  rw [RankUnit.rk_eq, RankUnit.rk_eq, RankUnit.val_inf, RankUnit.val_inf,
    rk_box h (fit n), rk_wet_box h (fit n) _ hab.le, sub_div]
  simp only [mix, div_eq_mul_inv, mul_inv_rev]
  ring

theorem washPair : WashPair where
  thin h _ _ x y hx hy p hp a b hab w B fit band slim := by
    have ht := tendsto_tariff_thin w B fit band slim
    exact wash h hab fit
      (fun n => x.dry (w n) (B n)) (fun n => y.dry (w n) (B n))
      (fun n => x.wet (w n) (B n) p a b) (fun n => y.wet (w n) (B n) p a b)
      (ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1)
      (fun n => ⟨hx.dry _ _ (fit n), hy.dry _ _ (fit n)⟩)
      (fun n => ⟨hx.wet _ _ _ _ _ (fit n) hp hab, hy.wet _ _ _ _ _ (fit n) hp hab⟩)
      (fun s => (hx.bill s).fading hp hab fit ht) (fun s => (hy.bill s).fading hp hab fit ht)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
