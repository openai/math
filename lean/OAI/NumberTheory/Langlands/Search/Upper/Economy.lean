module

public import OAI.NumberTheory.Langlands.Search.Setup.Degrees
public import OAI.NumberTheory.Langlands.Search.ScanResults.ScanApi
public import OAI.NumberTheory.Langlands.Search.Upper.Estimates

/-!
# Budget scales

Affordability of a small `fee` per leaf, due to the match in degrees
between label counts and K factors (the effective number of high
levels), and other elementary scale consequences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Filter Real

theorem pos_base (g n : ℕ) : 0 < tailBase g n := exp_pos _

theorem pos_tol (n : ℕ) : 0 < tolerance n := rpow_pos_of_pos (N_pos' _) _

theorem pos_dust (g n : ℕ) : 0 < dust g n := mul_pos (pos_base ..) (exp_pos _)

/-- Even smaller error per level. Still bigger than the square of tailBase. -/
def burr (g n : ℕ) := tailBase g n * exp (-2*(B n : ℝ)^2)

theorem pos_burr (g n : ℕ) : 0 < burr g n := mul_pos (pos_base ..) (exp_pos _)

theorem burr_mul (g n : ℕ) :
    burr g n * exp ((B n : ℝ)^2) = dust g n := by
  rw [burr, mul_assoc, ← exp_add, dust]
  ring_nf

variable {I : Type} (d : Setup I)

theorem degTol : d.Deg (fun w => tolerance (d.n w.2)) (-(1/100)) :=
  (d.degN.rpow _).adjust (mul_one _)

theorem degFee :
    d.Deg (fun w => fee d.g (d.n w.2) / tailBase d.g (d.n w.2))
      (-100*(d.g+1:ℝ)-1/200) := by
  refine (((degTol d).sqrt.div d.degT).adjust (by ring)).congr ?_
  refine Eventually.of_forall fun w => ?_
  have := pos_base d.g (d.n w.2)
  dsimp only [fee]
  field_simp

theorem base_sq_le_burr :
    ∀ᶠ w in d.W.f, tailBase d.g (d.n w.2)^2 ≤ burr d.g (d.n w.2) := by
  filter_upwards [(d.degTwo.mul d.degB).le d.degT (by linarith)] with w hw
  rw [burr, sq, mul_le_mul_iff_right₀ (pos_base ..), tailBase, exp_le_exp]
  have := pow_le_pow_left₀ (mul_nonneg (by norm_num) (B_pos' _).le) hw 2
  linarith

variable {d} {x : d.Ω → ℝ} {a : ℝ}

theorem protect (hx : d.Deg x a) :
    ∀ᶠ w in d.W.f, x w * burr d.g (d.n w.2) ≤ dust d.g (d.n w.2) := by
  filter_upwards [hx.le_exp_B_sq] with w hw
  rw [mul_comm, ← burr_mul]
  exact mul_le_mul_of_nonneg_left hw (pos_burr ..).le

theorem pay (hx : d.Deg x a) :
    ∀ᶠ w in d.W.f, x w * dust d.g (d.n w.2) ≤ fee d.g (d.n w.2) := by
  filter_upwards [(hx.div (degFee d)).le_exp_B_sq, (degFee d).pos] with w hw hp
  rw [div_le_iff₀ hp, ← mul_div_assoc, le_div_iff₀ (pos_base ..), mul_comm (exp _)] at hw
  rwa [dust, exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]

variable (d)

def labelsDegree (g i : ℕ) : ℝ :=
  ∑ j ∈ rest g i, (200*(g+1:ℝ) + if j = 0 then 8 else 4)

theorem ld_nn (g i : ℕ) : 0 ≤ labelsDegree g i :=
  Finset.sum_nonneg fun j _ => by split <;> positivity

theorem degCount (i : ℕ) :
    d.Deg (fun w => count d.g (d.n w.2) i)
      (labelsDegree d.g i + 200*(d.g+1:ℝ)) := by
  refine ((d.degProd (rest d.g i) fun j _ => d.degLab j).mul d.degWin).congr ?_
  refine Eventually.of_forall fun w => ?_
  dsimp only [count, Leaf]
  rw [Fintype.card_prod _ (Win ..), Fintype.card_pi, Nat.cast_mul, Nat.cast_prod,
    ← Finset.prod_attach]
  rfl

/-- Only finitely many values of the rest-set as depth varies. -/
theorem allDepth {P : d.Ω → ℝ → ℝ → Prop}
    (h : ∀ i, ∀ᶠ w in d.W.f, P w (count d.g (d.n w.2) i) (amount (d.cfg w) i)) :
    ∀ᶠ w in d.W.f, ∀ i, P w (count d.g (d.n w.2) i) (amount (d.cfg w) i) := by
  have hs := eventually_all.mpr fun i : Fin (d.g+2) => h i
  filter_upwards [hs] with w hw i
  let j : Fin (d.g+2) := ⟨min i (d.g+1), by omega⟩
  have eq : rest d.g i = rest d.g j.val := by
    ext k
    simp [rest, j]
    have := k.isLt; omega
  unfold count Leaf amount
  rw [eq]
  exact hw j

variable [ScanResults]

theorem degScan :
    d.Deg (fun w => pScan d.g (d.n w.2) 0 / tailBase d.g (d.n w.2))
      (100*(d.g+1:ℝ)) := by
  refine ((d.degT.div (d.degB.pow 10)).adjust (by ring)).squeeze
    ((d.degT.mul (d.degB.pow 10)).adjust (by ring)) ?_
  filter_upwards [d.W_n_top.eventually (ScanResults.bounds d.g)] with w hw
  rw [le_div_iff₀ (pos_base ..), div_le_iff₀ (pos_base ..),
    mul_comm _ (tailBase ..), ← mul_div_assoc,
    mul_comm _ (tailBase ..), ← mul_assoc]
  exact hw.2

theorem degAmount (i : ℕ) :
    d.Deg (fun w => amount (d.cfg w) i / tailBase d.g (d.n w.2))
      (100*(d.g+1:ℝ) + labelsDegree d.g i) := by
  refine ((degScan d).mul (d.degProd (rest ..) (fun j _ => d.degK j))).congr ?_
  exact Eventually.of_forall fun w => div_mul_eq_mul_div ..

theorem price_band :
    ∃ k : ℕ, ∀ᶠ w in d.W.f,
      2 * tailBase d.g (d.n w.2) ≤ (d.cfg w).mass ∧
      2 * (d.cfg w).mass ≤ (N (d.n w.2) : ℝ)^k * tailBase d.g (d.n w.2) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (100*(d.g+1:ℝ) + labelsDegree d.g 0)
  refine ⟨k, ?_⟩
  filter_upwards [d.degTwo.le (degAmount d 0) (by linarith [ld_nn d.g 0]),
    (d.degTwo.mul (degAmount d 0)).le (d.degN.pow k) (by linarith)] with w lo up
  rw [amount_root, le_div_iff₀ (pos_base ..)] at lo
  rw [amount_root, ← mul_div_assoc, div_le_iff₀ (pos_base ..)] at up
  exact ⟨lo,up⟩

private theorem afford {η : ℝ} (hp : 0 < η) :
    ∀ᶠ w in d.W.f, ∀ i, 0 < amount (d.cfg w) i ∧
      (count d.g (d.n w.2) i + 1) * fee d.g (d.n w.2) ≤ η * amount (d.cfg w) i := by
  refine allDepth d (P := fun w c a => 0 < a ∧ (c+1)*fee d.g (d.n w.2) ≤ η*a)
    fun i => ?_
  filter_upwards [(degAmount d i).pos, (((degCount d i).add d.degOne).mul (degFee d)).le
    ((d.degConst hp).mul (degAmount d i)) (by
      rw [max_eq_left (by linarith [ld_nn d.g i])]; linarith)] with w p h
  rw [div_pos_iff_of_pos_right (pos_base ..)] at p
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right (pos_base ..)] at h
  exact ⟨p,h⟩

theorem sharp {η : ℝ} (hp : 0 < η) :
    ∀ᶠ w in d.W.f, Sharp (d.cfg w) η := by
  filter_upwards [
    (degTol d).le (d.degConst (by norm_num : (0:ℝ) < 1/10)) (by norm_num),
    (degTol d).le (d.degConst hp) (by norm_num),
    eventually_all.mpr fun i => (d.degV i).le d.degOne (by split <;> norm_num),
    eventually_all.mpr fun i => d.degOne.le ((d.degK i).mul (degTol d)) (by split <;> linarith),
    afford d hp, base_sq_le_burr d, protect d.degOne, protect d.degT, protect d.degΛ,
    pay d.degOne, eventually_all.mpr fun i => pay (d.degK i)
    ] with w tiny tiny' v steep good sq single many scaled small tiny_dust
  rw [one_mul] at single small
  exact {
    c := d.c_pos
    t_pos := pos_tol _
    tiny, tiny', v, steep
    pos i := (good i).1
    cheap := sq.trans single
    cheap_many := le_trans (mul_le_mul_of_nonneg_left sq (T_pos' ..).le) many
    cheap_scaled := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left sq ((d.cfg w).Λ_pos d.c_pos).le).trans scaled
    small, tiny_dust
    afford i := (good i).2 }

end OAI.NumberTheory.Langlands.Search.Upper
