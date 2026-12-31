module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Shelf
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Strike
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Strike-payment criterion

For a fixed choice of parameters. Assumes a Shelf and clear standard
markers. To conclude the winding estimate it is sufficient to cover
the shortfall in one-prime addition loss (integrated over strikes).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price _root_.MeasureTheory ProbabilityTheory Real

variable {K : GField} {R : Arith} [R.Coherent] {v : R.Place} {b : ℝ}

/-- Strike payment: a function of bounded total upper integral
(on each symmetric interval) covers, with the strike's tuple
loss, the target scalar loss times expected squared age fraction. -/
def Payment (s : Arith.Specialization v) (X Y : R.Bundle)
    (P : Profile K.G → X.Cut) (I : FBand b) (M : K.G → Score2 Y.Cut)
    (c : K.G → ℝ) (κ D : ℝ) : Prop :=
  ∃ j : ℝ → ℝ, (∀ x y, IntervalIntegrable j volume x y) ∧
    (∀ T : ℝ, 0 ≤ T → (∫ z in (-T)..T, j z) ≤ D) ∧
    ∀ z : ℝ,
      scalarLoss s X P I c * (∫ t, sel κ z t ^ 2 ∂gaussianReal 0 1) ≤
        s.loss (X.tensor Y) (strike X Y P I M c κ z) + j z

variable {s : Arith.Specialization v} {X Y : R.Bundle} {I : FBand b}
    {M : K.G → Score2 Y.Cut} {κ : ℝ}

lemma Payment.mono {P : Profile K.G → X.Cut} {c D D'}
    (h : Payment s X Y P I M c κ D) (hd : D ≤ D') :
    Payment s X Y P I M c κ D' := by
  obtain ⟨j,hi,hb,hj⟩ := h
  exact ⟨j,hi,fun T ht => (hb T ht).trans hd,hj⟩

/-- Standard marker tuple. -/
structure Standard (Y : R.Bundle) (M : K.G → Score2 Y.Cut) : Prop where
  neutral : Y.Neutral
  rank : Y.rank = 1
  clear (i) : Y.ClearRay (M i).toScore
  law (i) : (M i).toScore.law = gaussianReal 0 1

variable [R.Excess] [s.Good] [R.NeutralTensor]

lemma Payment.integral {P : Profile K.G → X.Cut} {w : ℝ}
    {c D W D₀} {d : PosReal}
    (h : Payment s X Y P I M c κ D)
    (hf : CostFrame s X Y 1 w P I c d)
    (hb : Budget (scalarRotor s X P I) c W (bill X P I c) (scalarLoss s X P I c) D₀)
    (hm : Standard Y M) (hκ : 0 < κ) (hv : v.weight = 1)
    (hfin : X.height (P (coat I c)) ≠ ⊤) :
    IntegralBound (2 * (2 * D₀) * (1 + κ) + D) (X.height (P (coat I c)))
      (fun z => (X.tensor Y).height (⨆ i, strike X Y P I M c κ z i)) := by
  obtain ⟨j,hi,hD,hj⟩ := h
  have ha z := dial_clip hm.neutral hm.clear hf.nonneg hκ.le z
  have hn : (X.tensor Y).Neutral := hf.neutral.tensor hm.neutral
  refine IntegralBound.of_isolation hκ hfin (fun z => ?_) ?_ hi hD
    (mul_nonneg (by norm_num) hb.D_nonneg) (fun z r hr => ?_)

  · rw [strike_eq hf.toIsSlots hf.nonneg hκ.le, (hf.rational_join hm.neutral (ha z)).debit_recovers hn]
    exact ENNReal.ofReal_ne_top
  · exact ((Arith.Coherent.usc _).comp
      (strike_continuous hf.toIsSlots hf.nonneg hκ.le hf.fits)).measurable.neg.ereal_toENNReal
  · have hh := (hf.mix hm.rank (ha z) (μ := gaussianReal 0 1)
      (.of_forall (sel_mem κ z)) (sel_continuous κ z).aemeasurable (fun i =>
        ⟨_, (hm.clear i).grid hm.neutral, hm.law i, by
          simp_rw [mul_comm _ (c i)]
          exact realizes_clip ..⟩)).winding hb hr
    rw [rotor, ← strike_eq hf.toIsSlots, Arith.Specialization.burden, hn.debit_eq, hv, one_mul,
      bill, ← envelope] at hh
    linarith only [hh, hj z]

lemma IntegralBound.mono {H h D D'}
    (hb : IntegralBound D H h) (hle : D ≤ D') :
    IntegralBound D' H h where
  full_fin := hb.full_fin
  fin := hb.fin
  integrable := hb.integrable
  bound T ht := (hb.bound T ht).trans (by gcongr)

/-- Target excess payment from thermal estimates. -/
def fare (e : ℝ) (I : FBand b) (a κ q : ℝ) : ℝ :=
  e * I.lower * a^2 * I.len * (q / κ)

variable [KernelDiffAPI]

lemma Shelf.paid {P : (K : GField) → Profile K.G → X.Cut}
    {w : ℝ} {p : Nat.Primes} {F : GField} {C : Set K.G} {a e q d c : ℝ}
    (h : Shelf p s X w P)
    (hm : Standard Y M) (hI : I.len ≤ log 2) (hC : Coset F K C)
    (ha : 0 ≤ a) (hw : (coat I (cap C a)).mass < w) (hκ : 0 < κ) (hq : 0 ≤ q)
    (hd : Margin F K p d)
    (hp : Payment s X Y (P K) I M (cap C a) κ (fare e I a κ q))
    (hc : 4 * (300 + 3*d) ≤ c) (he : e ≤ c) :
    CostBound X Y (P K) I C M a κ w 1 q c := by
  obtain ⟨_,hf⟩ := h.costFrame hm.neutral (by rw [hm.rank]; exact one_pos) (cap_nonneg C ha) hw
  have hb := h.budget hI hC ha hw hd
  have hℓ := I.len_pos
  have hu := I.lower_pos
  have hl := log_nonneg (show 1 ≤ 2/I.len from
    (one_le_div hℓ).mpr (hI.trans (log_le_self (by norm_num))))
  constructor

  · dsimp only
    rw [← coat_cap, one_mul, mul_one]
    apply hb.error.trans
    have hd₀ := (abs_nonneg _).trans hd.base
    have : 300 + 3*d ≤ c := by linarith
    gcongr
  · simp_rw [← coat_cap, wind_eq_strike hf.toIsSlots]
    refine (hp.integral hf hb hm hκ h.weight ((h.tariff K).finite _ _ hw)).mono ?_
    rw [fare, mul_one, mul_add _ _ (q/κ)]
    apply add_le_add
    · apply le_trans (b := (4 * (300 + 3*d)) * I.lower * a^2 * I.len *
        ((1+κ)*log (2/I.len))) (le_of_eq (by ring))
      gcongr
    · gcongr

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
