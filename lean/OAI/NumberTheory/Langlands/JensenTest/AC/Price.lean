module

public import OAI.NumberTheory.Langlands.JensenTest.AC
public import OAI.NumberTheory.Langlands.Tensor.Law
import OAI.NumberTheory.Langlands.JensenTest.AC.Interpolate
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import OAI.NumberTheory.Langlands.Tensor.Calc

/-!
# Jensen inequality for analytic arrays

We interpolate entries simultaneously on tensor powers. Only polynomially
many functions (monomials) need interpolating, making the folding loss negligible.
-/

public section

namespace OAI.NumberTheory.Langlands.JensenTest.AC

open Tensor Real Filter Topology

variable {Ω K X : Type} [TopologicalSpace Ω] [NormedField K]
  {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}
  {p : Price X K} {τ : Tariff K}

private lemma fold (h : J.AC R)
    (hp : p.Law τ) (side : τ.side = 0) (ab : ∀ x, τ.abs x = ‖x‖)
    {α B : Type} [Finite α] [Fintype B]
    {s : Finset X} (hs : s.Nonempty) {A : Format X α} (hA : A.On s)
    {t : Ω → α → K} {f : B → Ω → K} (hf : ∀ b, f b ∈ R)
    (ht : ∀ i, ∃ b, ∀ x, t x i = f b x)
    {g : Ω → ℝ} (hg : HasBound g) (le : ∀ x, p.eval A (t x) ≤ g x) :
    p.eval A (t J.center) ≤
      ↑(J.source g + 1 + p.width τ s * log (Fintype.card B)) := by
  let e := (Fintype.equivFin B).symm
  have na := τ.isNonarchimedean side
  rw [funext ab] at na
  obtain ⟨w,c,hc,hf⟩ := h.interpolate na (hg.div_const τ.scale)
    (fun i => hf (e i)) (one_div_pos.mpr τ.scale_pos)
  let v i j := c i * t (w i) j
  have eqn : t J.center = fun j => ∑ᶠ i, v i j := by
    funext j
    obtain ⟨b,hb⟩ := ht j
    obtain ⟨i,rfl⟩ := e.surjective b
    simpa only [v,hb,finsum_eq_sum_of_fintype] using hf i
  rw [eqn]
  apply (hp.sum_le s hs hA v).trans
  rw [side, mul_zero, add_zero, WithBot.coe_add]
  have hh i : p.eval A (v i) ≤ ↑(J.source g + 1) := by
    have b : τ.charge (c i) ≤ ↑(J.source g + 1 - g (w i)) := by
      rw [τ.charge_le_iff, ab, Tariff.size, mass, ← WithBot.coe_mul, wexp_coe]
      apply (hc i).trans
      rw [Mean.div_const]
      exact exp_le_exp.mpr (le_of_eq (by ring))
    unfold v
    rw [hp.smul]
    exact (add_le_add b (le _)).trans (by rw [← WithBot.coe_add, sub_add_cancel])
  simpa only [Nat.card_fin] using soft_le (hp.width_nonneg s) hh

private lemma lower_scale {x : WithBot ℝ} {y c : ℝ}
    (h : ∀ n : ℕ, 0 < n →
      n * x ≤ ↑(n * y + 1 + c * log (n+1))) : x ≤ ↑y := by
  cases x with
  | bot => exact bot_le
  | coe x =>
    have n : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    have L := ((tendsto_const_nhds (x := 1+x-y)).div_atTop n).add
      ((isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp n).const_mul c)
    rw [mul_zero, add_zero] at L
    rw [WithBot.coe_le_coe, ← sub_nonpos]
    apply ge_of_tendsto L
    filter_upwards [eventually_gt_atTop 0] with i hi
    specialize h i hi
    rw [← WithBot.coe_natCast, ← WithBot.coe_mul, WithBot.coe_le_coe] at h
    simp only [Function.comp_apply, id_eq, ← mul_div_assoc, ← add_div]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith

private lemma scale {x : WithBot ℝ} {y z : ℝ}
    (h : x ≤ y) (hz : 0 < z) : ↑z * x ≤ ↑(z * y) := by
  cases x with
  | bot => rw [WithBot.mul_bot (by exact_mod_cast hz.ne')]; exact bot_le
  | coe =>
    rw [← WithBot.coe_mul, WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_left (WithBot.coe_le_coe.mp h) hz.le

theorem price [Nonempty X] (h : J.AC R)
    (hp : p.Law τ) (side : τ.side = 0) (ab : ∀ x, τ.abs x = ‖x‖)
    {α : Type} [Finite α] (A : Format X α)
    {t : Ω → α → K} (ht : ∀ i, (fun x => t x i) ∈ R)
    {g : Ω → ℝ} (hg : HasBound g) (le : ∀ x, p.eval A (t x) ≤ g x) :
    p.eval A (t J.center) ≤ J.source g := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨x⟩ := ‹Nonempty X›
  let s := insert x A.support
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hA : A.On s := A.on_support.mono (Finset.subset_insert ..)
  refine lower_scale (c := p.width τ s * Fintype.card α) (fun n hn => ?_)
  have hon : (A.pow n).On s := fun _ ha _ _ _ => hA ha _ _
  let f (b : α → Fin (n+1)) : Ω → K :=
    ∏ i, (fun x => t x i) ^ (b i).val
  have hf b : f b ∈ R := R.prod_mem (fun i _ => R.pow_mem (ht i) _)
  have hit (j : Fin n → α) : ∃ b, ∀ x, tpow (t x) n j = f b x := by
    let count i := (Finset.univ.filter (j · = i)).card
    have hc i : count i ≤ n := by
      simpa using Finset.card_filter_le Finset.univ (j · = i)
    refine ⟨fun i => ⟨count i, Nat.lt_succ_of_le (hc i)⟩, fun x => ?_⟩
    simp [tpow, tpi, f, finprod_eq_prod_of_fintype, count,
      ← Finset.prod_fiberwise' Finset.univ j (t x)]
  have up y : p.eval (A.pow n) (tpow (t y) n) ≤ ↑(n * g y) := by
    rw [hp.eval_pow, ← WithBot.coe_natCast]
    exact scale (le y) (by positivity)
  simpa only [hp.eval_pow, Mean.const_mul, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, log_pow, mul_assoc] using
    h.fold hp side ab hs hon hf hit (hg.const_mul n) up

end OAI.NumberTheory.Langlands.JensenTest.AC
