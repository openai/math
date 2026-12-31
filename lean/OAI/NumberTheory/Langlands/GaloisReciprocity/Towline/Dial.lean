module

public import OAI.ArithmeticGeometry.Langlands.Packing
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.Normed.Group.AddCircle
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Characters
import OAI.ArithmeticGeometry.Langlands.House.Coordinates

/-!
# Dual characters on growing residue rings
-/

noncomputable section


namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Towline

open ArithmeticGeometry.Langlands WeightMonodromy

open Real Filter NumberField
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Through height exp(4m), approximate every character to error exp(-3m)
using a depth O(m). -/
private lemma precision (c : Codec E K) :
    ∃ B > 0, ∀ᶠ m : ℝ in atTop, ∃ n : ℕ, (n : ℝ) ≤ B * m ∧
      ∀ Q : 𝓞 E →+ UnitAddCircle, ∃ χ : Word K n →+ UnitAddCircle,
        ∀ x : 𝓞 E, house (x : E) ≤ exp (4*m) →
          ‖χ (c.red n x) - Q x‖ ≤ exp (-3*m) := by
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : 𝓞 E ≃ₗ[ℤ] (ι → ℤ) := (RingOfIntegers.basis E).equivFun
  let d := Fintype.card ι
  obtain ⟨C, hC, coord⟩ := House.coordinate_bounds E
  have cp := zero_lt_one.trans_le hC
  let L := log c.base
  have lp : 0 < L := log_pos c.one_lt_base
  refine ⟨9 / L + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (4*C)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop ((2:ℝ)^d*d*C))]
    with m hm big big'
  let n := ⌈(9/L)*m⌉₊
  have mp := zero_lt_one.trans_le hm
  refine ⟨n, (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [add_mul, one_mul]; gcongr), ?_⟩
  have width : exp (9*m) ≤ c.base ^ n := by
    rw [← exp_log (pow_pos c.base_pos n), exp_le_exp, log_pow, ← div_le_iff₀ lp]
    simpa [n, div_mul_eq_mul_div] using Nat.le_ceil ((9/L)*m)
  let N := ⌈exp (8*m)⌉₊
  have np : 0 < N := Nat.ceil_pos.mpr (exp_pos _)
  intro Q
  obtain ⟨χ, hχ⟩ := LT.approximate_character
    ((c.red n).toAddMonoidHom.comp b.symm.toLinearMap.toAddMonoidHom)
    (Q.comp b.symm.toLinearMap.toAddMonoidHom) (fun _ => N) (fun _ => np) (by
      intro x hx h
      have sx : ‖x‖ ≤ (2:ℝ)*N := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        rw [Int.norm_eq_abs]
        exact_mod_cast (hx i).le
      by_contra ne
      refine (c.spacing (x := b.symm x) h (by simpa)).not_gt ?_
      refine ((coord (b.symm x)).2).trans_lt ?_
      change C * ‖b (b.symm x)‖ < _
      rw [LinearEquiv.apply_symm_apply]
      refine (mul_le_mul_of_nonneg_left sx cp.le).trans_lt ?_
      have sn : (N:ℝ) < 2 * exp (8*m) :=
        (Nat.ceil_lt_add_one (exp_pos _).le).trans_le (by
          linarith only [one_le_exp_iff.mpr (show 0 ≤ 8*m by positivity)])
      calc
        _ < C * (2 * (2 * exp (8*m))) := by gcongr
        _ = 4*C * exp (8*m) := by ring
        _ ≤ exp m * exp (8*m) := by gcongr
        _ ≤ _ := by rwa [← exp_add, show m+8*m = 9*m by ring])
  refine ⟨χ, fun x hx => ?_⟩
  specialize hχ (b x)
  change ‖χ (c.red n (b.symm _)) - Q (b.symm _)‖ ≤ _ at hχ
  rw [LinearEquiv.symm_apply_apply] at hχ
  refine hχ.trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (g := fun _ => C * exp (4*m) / N) (fun i _ => ?_)) (by positivity)).trans ?_)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm (b x) i).trans
      ((coord x).1.trans (mul_le_mul_of_nonneg_left hx cp.le))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← mul_div_assoc, ← mul_assoc, div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right big' (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le)
  rw [← exp_add, ← exp_add]
  exact le_of_eq (by ring_nf)

private def look (i : (E →+* ℂ) × Bool) : E →+ ℝ :=
  if i.2 then Complex.reAddGroupHom.comp i.1.toAddMonoidHom
  else Complex.imAddGroupHom.comp i.1.toAddMonoidHom

private lemma look_le (i : (E →+* ℂ) × Bool) (x : E) : |look i x| ≤ house x := by
  refine le_trans ?_ (norm_embedding_le_house x i.1)
  unfold look
  split
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private lemma look_large (x : E) {r : ℝ} (hr : 0 ≤ r) (hx : r < house x) :
    ∃ i : (E →+* ℂ) × Bool, r ≤ 2*|look i x| := by
  by_contra! small
  apply hx.not_ge
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro j
  change ‖j x‖ ≤ r
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hr : 2*|(j x).re| < r := small (j, true)
  have hi : 2*|(j x).im| < r := small (j, false)
  linarith only [hr, hi]

/-- A finite family of dials collectively lights up on the whole shell. -/
public theorem shell (c : Codec E K) :
    ∃ B > 0, ∃ C ≥ (1:ℝ), ∀ᶠ m : ℝ in atTop, ∀ W ≥ m, ∃ n : ℕ, (n : ℝ) ≤ B * W ∧
      ∃ χ : (E →+* ℂ) × Bool → Word K n →+ UnitAddCircle, ∀ x : 𝓞 E,
        let u := c.red n x
        let h := house (x : E)
        (h ≤ exp (W-2*m) → ∀ i, ‖χ i u‖ ≤ exp (-2*m)) ∧
        (exp W ≤ h → h ≤ exp (W+1) →
          ∃ i, ‖χ i u‖ ∈ Set.Icc (C⁻¹ * exp (-m)) (C * exp (-m))) := by
  obtain ⟨B, bp, prec⟩ := precision c
  let C := 4 * exp 2
  have cp : 2 ≤ C := by unfold C; linarith only [add_one_le_exp 2]
  have cp' : 0 < C := by linarith only [cp]
  refine ⟨B, bp, C, by linarith only [cp], ?_⟩
  obtain ⟨P,g⟩ := eventually_atTop.mp prec
  filter_upwards [eventually_ge_atTop P, eventually_ge_atTop 1,
    tendsto_exp_atTop.eventually (eventually_ge_atTop C)] with m h hm gain W hw
  obtain ⟨n, hn, approx⟩ := g W (h.trans hw)
  let Q (i : (E →+* ℂ) × Bool) : 𝓞 E →+ UnitAddCircle :=
    { toFun := fun x => ↑(exp (-W-1-m) * look i x)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  choose χ hχ using fun i => approx (Q i)
  refine ⟨n, hn, χ, fun x => ?_⟩
  intro u h
  have top (hi : h ≤ exp (W+1)) i :
      exp (-W-1-m)*|look i (x:E)| ≤ exp (-m) := by
    apply (mul_le_mul_of_nonneg_left ((look_le ..).trans hi) (exp_pos _).le).trans
    rw [← exp_add]
    exact le_of_eq (by ring_nf)
  have reading (hi : h ≤ exp (W+1)) i :
      abs (‖χ i u‖ - exp (-W-1-m)*|look i (x:E)|) ≤ exp (-3*m) := by
    have e : ‖Q i x‖ = exp (-W-1-m)*|look i (x:E)| := by
      rw [← abs_of_pos (exp_pos (-W-1-m)), ← abs_mul]
      apply (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr
      rw [abs_mul, abs_of_pos (exp_pos _), abs_one]
      apply (top hi i).trans
      rw [exp_neg, inv_eq_one_div]
      gcongr
      exact cp.trans gain
    rw [← e]
    exact (abs_norm_sub_norm_le ..).trans ((hχ i x (hi.trans
      (exp_le_exp.mpr (by linarith only [hm,hw])))).trans
      (exp_le_exp.mpr (by linarith only [hw])))
  have tail : exp (-3*m) ≤ exp (-m) :=
    exp_le_exp.mpr (by linarith only [hm])
  constructor
  · intro small i
    have hi := small.trans (exp_le_exp.mpr (show W-2*m ≤ W+1 by linarith only [hm]))
    have s : exp (-W-1-m)*|look i (x:E)| ≤ exp (-3*m) := by
      apply (mul_le_mul_of_nonneg_left ((look_le ..).trans small) (exp_pos _).le).trans
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only)
    apply le_trans (b := exp (-3*m)*2)
    · linarith only [(abs_le.mp (reading hi i)).2, s]
    apply (mul_le_mul_of_nonneg_left (cp.trans gain) (exp_pos _).le).trans
    rw [← exp_add]
    exact le_of_eq (by ring_nf)
  intro bot hi
  have lo : exp (W-1) < h := (exp_lt_exp.mpr (by linarith only)).trans_le bot
  obtain ⟨i, low⟩ := look_large (x:E) (exp_pos _).le lo
  refine ⟨i, ?_, ?_⟩
  · have e : exp (-3*m) ≤ C⁻¹ * exp (-m) := by
      rw [inv_mul_eq_div, le_div_iff₀ cp']
      apply (mul_le_mul_of_nonneg_left gain (exp_pos _).le).trans
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [hm])
    have f := mul_le_mul_of_nonneg_left low (exp_pos (-W-1-m)).le
    rw [← exp_add, show -W-1-m+(W-1) = -m - 2 by ring, exp_sub,
      show exp (-m) / exp 2 = 4*(C⁻¹ * exp (-m)) by unfold C; field_simp] at f
    linarith only [f, e, (abs_le.mp (reading hi i)).1]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right cp (exp_pos _).le)
    linarith only [top hi i, (abs_le.mp (reading hi i)).2, tail]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Towline
