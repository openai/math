module

public import OAI.NumberTheory.ShaAV.MX.Bridge.OnPlate
public import OAI.NumberTheory.ShaAV.MX.Eval.Formula
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole

/-!
# Recording frame evaluations

Evaluate a column on a recorded family of arcs. We can record in
the same ring if pole and matrix coefficients are integral, and
the pole is avoided at the anchor.
-/

noncomputable section
namespace SAV.MX.Bridge

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.ShaFiniteness.Jets.Record OAI.NumberTheory.RankCircuits EC Cone

variable {X : AV} [X.Standard] {σ I : Type*} {l m n : ℕ}

local notation "R" => MvPowerSeries σ ℂ

private lemma clear (b : X.ι → ℂ) (t : X.Arc σ) (r : R)
    (hu : IsUnit (dot X b (iter X l (r • t.coord)))) (a : Atom X l m n) :
    dot X b (iter X l (r • t.coord)) ^ (m+n) *
      frameEval X b l (m+n) t (atom X l m n a) =
      (∏ i, r * t.coord (a.1 i)) * ∏ i, iter X l (r • t.coord) (a.2 i) := by
  have hf : dot X b (iter X l t.coord) = t.form (4 ^ l) (frame X b l) := by
    rw [iter_coord, dot_smul, form_frame]; rfl
  rw [iter_smul, dot_smul, hf] at hu ⊢
  rw [mul_pow, frameEval, mul_assoc, mul_left_comm _ (t.form (_ * _) _),
    ← mul_pow, series_cancel (IsUnit.mul_iff.mp hu).2, one_pow, mul_one,
    form_atom, iter_coord]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

variable [MetricKit] [X.Algebraic] {q : Nat.Primes} {e : ℂ ≃+* Cp q}
variable {b : X.ι → ℂ} (hs : X.slack (.fin e) = 1)
include hs
local notation "w" => World.fin e

private lemma anchor (t : X.Arc σ) {r : R}
    (hr : (w).v (Aug.res r) = X.weight w t.base)
    (hz : X.size w ((2 ^ l : ℕ) • t.base) ≤
      (w).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • t.base))) :
    1 ≤ (w).v (Aug.res (dot X b (iter X l (r • t.coord)))) := by
  rw [iter_smul, dot_smul, iter_coord, dot_smul,
    map_mul, map_pow, map_mul Aug.res, map_dot X b _ (PV.Inf.reduce _),
    PV.Inf.res_normer, PV.Inf.base_nsmul, dot_cplx,
    map_mul, map_pow, map_mul, hr, ← mul_assoc, mul_comm (_ ^ _),
    ← natAbs_sq, X.weight_normer, zpow_smul, X.weight_eq hs,
    inv_mul_eq_div, one_le_div (X.size_pos ..)]
  exact hz

variable {K : Amb} {P : Subring (I → MvPowerSeries σ ℂ)}
variable (hp : Plate K e P) (hX : X.Defined K)
variable (hb : Pole X K b)
include hp hX hb

public lemma On.column {o : I} {t : I → X.Arc σ} (ht : On e P o t)
    (hz : X.size w ((2 ^ l : ℕ) • (t o).base) ≤
      (w).v (b ⬝ᵥ X.coord ((2 ^ l : ℕ) • (t o).base)))
    {κ : Type} (M : Matrix (Atom X l m n) κ ℂ) (c : κ)
    (hc : ∀ a, M a c ∈ slice K e) :
    (fun i => frameEval X b l (m+n) (t i) (columns X M c)) ∈ P := by
  obtain ⟨r, hr, h⟩ := ht
  let u (i) := r i • (t i).coord
  have hi := hp.iter_mem hs hX (u := u) h l
  let f (i) := dot X b (iter X l (u i))
  have hbm (j) : b j ∈ slice K e := by
    refine ⟨hb.mem j, (hb.bound w j).trans ?_⟩
    simpa [hs] using X.weight_upper w 0
  have hf : f ∈ P := pi_sum_mem fun j _ => mul_mem (hp.const (hbm j)) (hi j)
  have hf0 : 1 ≤ (w).v (Aug.res (f o)) := anchor hs _ hr hz
  simp only [frameEval_columns, Algebra.smul_def]
  refine pi_sum_mem fun a _ => mul_mem (hp.const (hc a)) ?_
  refine hp.div (pow_mem hf (m+n)) ?_ o (by
    rw [Pi.pow_apply, map_pow, map_pow]; exact one_le_pow₀ hf0)
  simp only [Pi.pow_apply, f, u, fun i =>
    clear b (t i) (r i) (hp.unit_each hf o hf0 i) a]
  exact mul_mem (pi_prod_mem fun _ _ => h _) (pi_prod_mem fun _ _ => hi _)

end SAV.MX.Bridge
