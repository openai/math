module

public import OAI.NumberTheory.Langlands.LatticeModifications.MerMix

/-!
# Mixed estimate for Lang
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt Wall
variable {G : Ground} {F : FieldOver G} {n : ℕ} {E : Type}
local notation "ι" => algebraMap F.W F.Frame
variable {d d' : ℝ} {a b m : ℤ}

namespace MatFamily

open Filter Topology

private lemma bootstrap {P : ℝ → Prop} (p : ℝ) (hp : 1 < p)
    (hd : 0 < d) (h : ∀ᶠ c in 𝓝 0, P c)
    (step : ∀ c ≤ d, P (c / p) → P c) : P d := by
  obtain ⟨k,hk⟩ := ((tendsto_const_nhds (x := d)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp)
    |>.eventually h).exists
  change P (d / p^k) at hk
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    rw [pow_succ,div_mul_eq_div_div] at hk
    exact ih (step _ (div_le_self hd.le (one_le_pow₀ hp.le)) hk)

local notation "Φ" s:arg => shiftMap s Frame.frob.toRingHom

variable {x y : MatFamily n E F.Frame}

lemma Mix.bootstrap (s : Equiv.Perm E) (hd : 0 < d) (hm : 0 ≤ m)
    (lang : x = (Φ s) x * y) (hy : Mix F d (y-1) m)
    (hx : ∀ᶠ c in 𝓝 0, Mix F c (x-1) m) : Mix F d (x-1) m := by
  have hp : 1 < (G.p : ℝ) := by exact_mod_cast (Fact.out : G.p.Prime).one_lt
  refine MatFamily.bootstrap _ hp hd hx fun c hc h => ?_
  have := h.frob s
  rw [map_sub,map_one,mul_div_cancel₀ _ (by linarith)] at this
  have hy0 : Mix F d y 0 := by simpa using (hy.mono hm).add .one
  rw [lang,← sub_add_sub_cancel _ y,show (Φ s) x * y - y = ((Φ s) x - 1)*y by rw [sub_mul,one_mul]]
  exact ((this.mul (hy0.shrink hc)).mono (by omega)).add (hy.shrink hc)

end MatFamily

namespace Gauge

open MatFamily Filter Topology

local notation "Φ" s:arg => Gauge.shiftMap s Frame.frob.toRingHom

/-- Trip blended to high order, marking close reductions: closing frames blend. -/
lemma Blend.lang [Finite E] {x y u v : Gauge n E F.Frame} (s : Equiv.Perm E)
    (hd : 0 < d) (hm : 0 ≤ m)
    (hx : x = (Φ s) x * u) (hy : y = (Φ s) y * v)
    (px : Debt F d x b) {l} (t : Blend F d u v l a)
    (red : (MatFamily.map (Frame.red G.p F.K) (matrix y - matrix x)).Fil l)
    (h₁ : m ≤ l-a-b-b) (h₂ : m ≤ l-b) :
    Blend F d x y m b := by
  have hp : d ≤ G.p*d := le_mul_of_one_le_left hd.le
    (by exact_mod_cast (Fact.out : G.p.Prime).one_lt.le)
  suffices h : Mix F d (matrix (y*x⁻¹) - 1) m by
    refine ⟨px,?_⟩
    have := h.mul px.1
    rw [sub_mul,one_mul,← map_mul,inv_mul_cancel_right] at this
    exact this
  refine Mix.bootstrap s hd hm (y := matrix ((Φ s) x * v * x⁻¹)) ?_ ?_ ?_
  · rw [← matrix_shiftMap,← map_mul,map_mul (Φ s),map_inv,
      ← mul_assoc,← mul_assoc,inv_mul_cancel_right,← hy]
  · have : matrix ((Φ s) x) * matrix u * matrix x⁻¹ = 1 := by
      rw [← map_mul,← hx,matrix_mul_matrix_inv]
    rw [map_mul,map_mul,← this,← sub_mul,← mul_sub]
    exact ((((px.frob s).shrink hp).1.mul t.sub).mul px.2).mono (by omega)
  · filter_upwards [Mix.of_red red, gt_mem_nhds hd] with c h hc
    rw [map_mul,← matrix_mul_matrix_inv x,← sub_mul]
    exact (h.mul (px.2.shrink hc.le)).mono h₂

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
