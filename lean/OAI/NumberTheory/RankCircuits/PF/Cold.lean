module

public import OAI.NumberTheory.RankCircuits.PF.Prices

/-!
# Trivial session

Calibrating the market clock by failure of a modular comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

/-- Real-part character. -/
def fourier (t : ℝ) : ℂ →+ UnitAddCircle :=
  (res.comp (AddMonoidHom.mulLeft t)).comp Complex.reAddGroupHom

lemma circle_le_one (x : UnitAddCircle) : ‖x‖ ≤ 1 := by
  cash [AddCircle.norm_le_half_period (x := x) 1 one_ne_zero]

lemma admits_trivial (χ : K →+ UnitAddCircle) : Admits (trivAV K) χ 0 := by
  intro z
  rcases eq_or_ne z 0 with rfl|h
  · simp
  simpa [trivAV,h] using circle_le_one (χ z)

lemma fourier_test : 1/8 < ‖fourier (1/3) 1‖ := by
  change 1/8 < ‖((1/3 * (1:ℂ).re : ℝ) : UnitAddCircle)‖
  rw [AddCircle.norm_eq]
  norm_num

def Market.cold (P : Market V S) : Session P ℂ where
  v := trivAV ℂ
  na := true
  k := 0
  knn := le_rfl
  kle := P.μpos.le
  nat := by
    intro _ n
    rcases eq_or_ne n 0 with rfl|h <;> simp [trivAV, *]
  arch := by simp
  test := ⟨_, admits_trivial _, fourier_test⟩


namespace Pattern

def asTensor (D : Pattern V) (K : Type) [Field K] : D.Y → K :=
  fun y => D.pat y

lemma nz (D : Pattern V) (K : Type) [Field K] : D.asTensor K ≠ 0 := by
  obtain ⟨y,h⟩ := D.hits
  exact Function.ne_iff.mpr ⟨y, by simp [asTensor,h]⟩

def place (D : Pattern V) (K : Type) [Field K] (i : V → S) : Goods S K :=
  pack (D.L.map i) (D.nz K)

end Pattern

open Modular

lemma error_dilate {d : ℕ} {x y : ℚ}
    (h : ‖res ((2^d)⁻¹ * x) - resQ y‖ ≤ err (2*d)) :
    Error d (x - 2^d * y) := by
  let z := (2^d)⁻¹ * (x:ℝ) - y
  have hz : ‖(z : UnitAddCircle)‖ ≤ err (2*d) := by
    change ‖res (_ - _)‖ ≤ _
    rw [map_sub]
    exact h
  rw [UnitAddCircle.norm_eq] at hz
  refine ⟨round z, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hz (by cash : (0:ℝ) ≤ 2^d)
  rw [err, two_mul, pow_add, mul_inv, mul_inv_cancel_left₀ (by cash)] at hh
  rw [← abs_of_pos (by cash : (0:ℝ) < 2^d), ← abs_mul] at hh

  have e : 2^d * (z - round z) = x - 2^d * (y:ℝ) - 2^d * round z := by cash
  rw [e, abs_of_pos (by cash : (0:ℝ) < 2^d)] at hh
  apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact hh

namespace Market

variable [Fintype V] [Nonempty V]

lemma detect (P : Market V S) (D : Pattern V) (n : ℕ)
    (hq : P.cold.raw ((D.place ℂ P.inc)^n) + P.μ * (2*(P.c*n:ℕ)) * log 2 ≤ P.m * n) :
    Approx (P.c*n) ((3*P.c + P.C)*n) (n/P.c)
      (D.L.pow n) (D.rat n) (P.L.pow n) (P.rat n) := by
  classical
  let T := tpow (D.asTensor ℂ) n
  let M := D.L.pow n
  rw [Pattern.place, pack_pow, Session.raw_pack] at hq
  have e : (D.L.map P.inc).pow n = M.map P.inc := (Layout.map_pi ..).symm
  rw [e] at hq
  let g (a : (Fin n → D.Y) × (Fin n → D.Y)) := if a.1 = a.2 then (1:ℕ) else 0
  have hg : Box ((M.map P.inc).prod (M.map P.inc)) g :=
    box_eq (M := M.map P.inc) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)

  let d := P.c*n
  let χ := fourier ((2^d)⁻¹)
  have ht : T ≠ 0 := tpow_ne_zero (D.nz ℂ) n
  have hs := P.cold.ask ht hg (admits_trivial χ) (2*d)
  obtain ⟨f,hf,he⟩ := hs.answer (n := n) (by cash [P.mpos])
  have hm : Small d ((2:ℚ)^d) := (Whole.two_pow d).small (by cash)
  refine ⟨_, ((Pure.const _ hm).mix.mul hf).mono (by cash) (by omega), fun x => ?_⟩
  rw [applyK, finsum_eq_sum_of_fintype]
  simp only [mul_assoc, ← Finset.mul_sum]
  apply error_dilate
  have hz : (T x).re = D.rat n x := by
    rw [show T x = ((↑(D.rat n x) : ℝ) : ℂ) by simp [T,Pattern.asTensor,Pattern.rat]]
    rfl
  have hresp : reply g χ T x = χ (T x) := by simp [reply,g,ite_smul]
  rw [← hz]
  specialize he x; rw [hresp] at he; exact he


/-- If D doesn't compare to the seed, we can set the market's clock to
get an expensive lot of D. -/
lemma separate {D Y : Pattern V}
    (h : ¬ Comparison D.L (D.asTensor ℚ) Y.L (Y.asTensor ℚ))
    {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hd : 0 < δ)
    (i : V → S) (hi : ∃ f, f ∘ i = id) :
    ∃ P : Market V S, P.toPattern = Y ∧ P.inc = i ∧ P.m = m ∧
      r*m - δ ≤ P.cold.Q (r • lot (D.place ℂ i)) := by
  unfold Comparison at h
  rw [not_forall] at h
  obtain ⟨c,h⟩ := h
  obtain ⟨hc,h⟩ := Classical.not_imp.mp h
  have hn := not_exists.mp h (3*c+Y.C)
  rw [eventually_atTop] at hn
  push Not at hn
  choose k hk bad using fun n => hn (n+1)
  have kp n : 0 < (k n : ℝ) := by cash [hk n]
  have kt : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun n => show n ≤ k n from (hk n).trans' (Nat.le_succ _)) tendsto_id)
  let μ := δ / (r * (2*c*log 2))
  let P : Market V S :=
    { toPattern := Y
      m := m, mpos := hm
      c := c, cpos := hc
      μ := μ, μpos := by cash
      ultra := Ultrafilter.of atTop
      ρ := fun n => r / k n
      ρpos := fun n => by cash [kp n]
      ρsmall := (tendsto_const_nhds.div_atTop kt).mono_left (Ultrafilter.of_le _)
      inc := i
      split := hi }
  have er n : P.ρ n * k n = r := div_mul_cancel₀ _ (kp n).ne'
  have t : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r) := by simp [er]
  refine ⟨P,rfl,rfl,rfl,ge_of_tendsto' (P.cold.limit (.pow t _)) (fun n => ?_)⟩
  have h : m * k n < P.cold.raw ((D.place ℂ i)^(k n)) + μ * (2*(c*k n:ℕ)) * log 2 :=
    lt_of_not_ge (fun h => bad n (P.detect D (k n) h))
  have hμ : μ * (r * (2*c*log 2)) = δ := div_mul_cancel₀ _ (by cash)
  cash -zeta only [h,hμ,P.ρpos n,er n, μ * (2*c*log 2)]

end Market
end OAI.NumberTheory.RankCircuits.PF
