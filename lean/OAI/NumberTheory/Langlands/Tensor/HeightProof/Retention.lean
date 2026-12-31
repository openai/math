module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Cost
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Value
public import OAI.NumberTheory.Langlands.Tensor.Modular.Fits
public import OAI.NumberTheory.Langlands.Tensor.Gates
import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic

/-!
# Retaining the spectrally cheap part

Given a decomposition/power as in Ledger, retain costly terms
(arithmetic cost threshold −d). The remainder costs little.
Conversely, the retained part is itself spectrally cheap, even
after contractions. We only test the latter *after* contracting
to the boundary, so can bound summation losses uniformly.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical


open Filter Modular

variable {X K γ J : Type} [Finite X] [Nonempty X] [Field K] {w : ℝ}
  [Finite γ] [Fintype J]

theorem log_le_fits {c} (hc : 0 ≤ c) (fit : Fits J c) :
    Real.log (Fintype.card J) ≤ c := by
  cases isEmpty_or_nonempty J
  · simpa
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine (fits_iff.mp fit).trans ?_
  calc
    _ ≤ Real.exp 1 ^ c := Real.rpow_le_rpow (by norm_num)
      (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) hc
    _ = _ := by rw [Real.rpow_def_of_pos (by positivity), Real.log_exp, one_mul]

theorem eval_spectrum_sum {p} (hp : p ∈ spectrum X K w) {c} (hc : 0 ≤ c)
    (fit : Fits J c) {A : Format X γ} {b : ℝ} {u : J → γ → K}
    (hu : ∀ j, p.eval A (u j) ≤ b) :
    p.eval A (∑ j, u j) ≤ ↑(b + w * c) := by
  let := Fintype.ofFinite X
  have e := hp.1.two
  rw [hp.2,WithBot.coe_eq_coe,
    show (Tariff.trivial (K := K)).side = 0 from rfl, add_zero] at e
  rw [mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' e]
  have hay : A.On Finset.univ := fun _ hx => (hx (Finset.mem_univ _)).elim
  refine (eval_sum hp.1 Finset.univ_nonempty hay hu).trans
    (WithBot.coe_le_coe.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (hp.1.width_nonneg _))))
  exact log_le_fits hc fit

variable {Z α : Type} [Finite Z] [Nonempty Z] [NumberField K] [Finite α]
  {S : Stage K} {σ : spectrum X K w → Price Z K}
  {e : X → Z} {l : ℝ}

/-- A proxy v at cost c for error, with O(h) projective bits,
price budget b (after any gate to boundary). -/
structure Proxy (S : Stage K) (w : ℝ) (e : X → Z) (s : Side)
    (F : Format Z α) (t v : α → K)
    (h c : ℝ) (b : spectrum X K w → ℝ) : Prop where
  bits : ∃ d : K, d ≠ 0 ∧ ∀ x, Bits (d * v x) h
  cost : Cost S s (t-v) c
  price : ∀ p : spectrum X K w, ∀ {β : Type} [Finite β] (A : Format X β),
    (A.map e).IsFull → ∀ g : Gates F (A.map e) K, p.1.eval A (g.apply v) ≤ b p

private theorem keep
    (he : ∀ p, (σ p).Law .trivial ∧ (σ p).along e = p.1)
    {u : J → α → K} {a : J → ℝ} {r h : ℝ}
    (hr : 0 ≤ r) (fit : Fits J r)
    (bits : ∃ d : K, d ≠ 0 ∧ ∀ j x, Bits (d * u j x) h)
    {s : Side} (cost : ∀ j, Cost S s (u j) (a j))
    {F : Format Z α} {b : spectrum X K w → ℝ}
    (hl : 0 ≤ l)
    (hp : ∀ p j, (σ p).eval F (u j) + ↑(l * a j) ≤ b p) (d : ℝ) :
    ∃ v, Proxy S w e s F (∑ j, u j) v (r+h) (-d+r)
      (fun p => b p + l*d + w*r) := by
  let v (j) := if -d ≤ a j then u j else (0 : α → K)
  refine ⟨∑ j, v j,?_,?_,?_⟩
  · obtain ⟨D,hD,hb⟩ := bits
    refine ⟨D,hD,fun x => ?_⟩
    rw [Finset.sum_apply,Finset.mul_sum]
    refine Bits.sum_const (fun j _ => ?_) (by simpa using fits_iff.mp fit)
    unfold v
    split
    · exact hb _ _
    · rw [Pi.zero_apply,mul_zero]; exact .zero
  · rw [← Finset.sum_sub_distrib]
    refine (Cost.sum (a := -d) (fun j => ?_)).mono (add_le_add le_rfl (log_le_fits hr fit))
    unfold v
    split
    · rw [sub_self]; exact .zero
    · rw [sub_zero]; exact (cost j).mono (by linarith)
  · intro p β _ A full g
    rw [Gates.apply_sum]
    refine eval_spectrum_sum p.2 hr fit (fun j => ?_)
    obtain ⟨law,along⟩ := he p
    rw [← along, Price.along_eval]
    have hi : (σ p).eval (A.map e) (g.apply (v j)) ≤ (σ p).eval F (v j) :=
      law.of_restricts (g.restricts full _)
    refine hi.trans ?_
    unfold v
    split
    · next hj =>
        calc
          _ = ((σ p).eval F (u j) + ↑(l*a j)) + ↑(-(l*a j)) := by
            rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]
          _ ≤ _ := by
            rw [WithBot.coe_add]
            exact add_le_add (hp p j) (WithBot.coe_le_coe.mpr (by nlinarith))
    · rw [law.bot_iff.mpr rfl]; exact bot_le

omit [Finite Z] [Nonempty Z] [Finite α] in
theorem Proxy.mono {F : Format Z α} {t v : α → K}
    {s h c b h' c' b'} (p : Proxy S w e s F t v h c b)
    (hh : h ≤ h') (hc : c ≤ c') (hb : ∀ i, b i ≤ b' i) :
    Proxy S w e s F t v h' c' b' := by
  obtain ⟨⟨d,hd,h⟩,cost,price⟩ := p
  exact ⟨⟨d,hd,fun x => (h x).mono hh⟩,cost.mono hc,
    fun i _ _ A full g => (price i A full g).trans (WithBot.coe_le_coe.mpr (hb i))⟩

/-- Apply retention with prescribed error-accuracy threshold c (rate). -/
theorem Ledger.proxy
    (he : ∀ p, (σ p).Law .trivial ∧ (σ p).along e = p.1)
    {F : Format Z α} {t : α → K} {b : spectrum X K w → ℝ}
    (hw : 0 < w) (hl : 0 < l)
    (H : Ledger S σ l F t b)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, ∀ᶠ n : ℕ in atTop, ∀ s,
      ∃ v, Proxy S w e s (F.pow n) (tpow t n) v (h*n) (-c*n)
        (fun p => (b p + l*c + ε)*n) := by
  let r := ε / (l+w)
  have hr : 0 < r := by unfold r; positivity
  have heq : ε = (l+w)*r := by
    unfold r
    field_simp
  obtain ⟨k,h,power⟩ := H
  refine ⟨r+h,?_⟩
  filter_upwards [slack_affine hr zero_le_one zero_le_one k] with n hn s
  obtain ⟨J,_,u,a,hk,hb,eq,hcost,hp⟩ := power n s
  have fit : Fits J (r*n) := by
    rw [fits_iff]
    apply le_trans _ hn
    rw [one_mul]
    exact_mod_cast hk
  rw [eq]
  obtain ⟨v,p⟩ := keep he (by positivity) fit hb hcost hl.le (b := fun p => n * b p)
    hp ((c+r)*n)
  exact ⟨v,p.mono (by rw [add_mul]) (by linarith)
    (fun i => by rw [heq]; exact le_of_eq (by ring))⟩

end OAI.NumberTheory.Langlands.Tensor.HeightProof
