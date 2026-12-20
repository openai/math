module

public import OAI.NumberTheory.ShaAV.Metric.Inertia
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.Smooth.SystemArith

/-! ## Inertia preserves residues in scaled parameter coordinates -/

public section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable [NNData] [NNTheory] [Pads] {X : AV} {K : Amb} {p : Nat.Primes} {e : Pad p}

local notation "v" => World.v (World.fin e)

lemma inertia_parameter (hK : X.Defined K) (hpad : K ≤ padAlg e)
    {z x : X} (hz : X.Rat K z) (hx : X.Rat (padAlg e) x)
    {g} (hg : g ∈ inertia e) (hfix : Fixes g K) {i : Fin X.g} {n : ℕ}
    (h : v (X.param.eval (x-z) i) = (p.val : ℝ)⁻¹ ^ n) :
    v (X.param.eval (X.act g x - z) i - X.param.eval (x-z) i) < (p.val : ℝ)⁻¹ ^ n := by
  let t (y : X) := X.param.eval (y-z) i / (p.val : ℂ) ^ n
  have ht (σ : AutC) (hσ : Fixes σ K) : σ (t x) = t (X.act σ x) := by
    simp only [t, map_div₀, map_pow, map_natCast]
    rw [← ((X.param_defined hK).stable hσ).eval_act (hK hσ), (hK hσ).act_sub, hz.act hσ]
  have hm : t x ∈ padAlg e :=
    mem_iff_fixed.mpr fun σ hσ => by rw [ht σ (hσ.mono hpad), hx.act hσ]
  have hp : 0 < (p.val : ℝ)⁻¹ ^ n := pow_pos (inv_pos.mpr (by exact_mod_cast p.property.pos)) _
  have hb : v (t x) ≤ 1 := by
    unfold t
    rw [map_div₀, map_pow, World.v_p, h, div_self hp.ne']
  have hr : v (g (t x) - t x) < 1 := Pads.residue hg hm hb
  rw [ht g hfix] at hr
  unfold t at hr
  rwa [← sub_div, map_div₀, map_pow, World.v_p, div_lt_one hp] at hr

end SAV.Mark
