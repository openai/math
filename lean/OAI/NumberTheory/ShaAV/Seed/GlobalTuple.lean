module

public import OAI.NumberTheory.ShaAV.Seed.Harvest
public import OAI.NumberTheory.ShaAV.Seed.SecCRT

/-!
# Global tuple of sections for a request

Apply the rounding lemma at the marked prime and the auxiliary prime at
which we will force the majority orbit. Establish the bounds needed to
apply the arithmetic CI estimate.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real Module

variable [NNData] {X : AV} [X.Standard] {K : Amb} [NumberField K]
variable {u : ParamV} {R : ℝ} {p q : Nat.Primes}

omit [NNData] in
private lemma round_bound
    (hi : Fintype.card X.ι ≤ u.Y) (hp : log p.val ≤ 2 * u.P) (hq : log q.val ≤ u.Y)
    (hk : adelicCost K ≤ ell u) (hr : 1 ≤ R) :
    u.X * R * ell u + log (finrank ℂ (X.sec 1 (ell u))) + adelicCost K +
      (2 * log p.val + 2 * log q.val) ≤ limit u R := by
  have hdim : log (finrank ℂ (X.sec 1 (ell u))) ≤ ell u :=
    (X.log_finrank_sec_le ..).trans (by money only [hi])
  have hcost : (4 : ℝ) * ell u ≤ u.X * R * ell u := by money only [hr]
  have hpl : 2 * log p.val ≤ ell u := by money only [hp]
  have hql : 2 * log q.val ≤ ell u := by money only [hq]
  unfold limit
  linarith only [hdim, hk, hcost, hpl, hql]

variable {m : ℕ} {ι : Type} {z : Pad p → ι → X}

theorem global_tuple [MetricKit] [X.Algebraic]
    (hd : X.Defined K)
    (hi : Fintype.card X.ι ≤ u.Y) (hp : log p.val ≤ 2 * u.P) (hq : log q.val ≤ u.Y)
    (hk : adelicCost K ≤ ell u) (hr : 1 ≤ R)
    (hs : X.sec 1 (ell u) ≤ Submodule.span ℂ (family u K m z R))
    (hpq : p ≠ q)
    {a : Pad p → Fin X.g → X → ℂ}
    (ha : ∀ e i, X.Target 1 (ell u) X.act K e (a e i))
    {b : Pad q → Fin X.g → X → ℂ}
    (hb : ∀ e i, X.Target 1 (ell u) X.act K e (b e i)) :
    ∃ f : Fin X.g → X → ℂ, (∀ i, X.SmallSec 1 (ell u) X.act K (limit u R) (f i)) ∧
      (∀ e, IsRep K e → ∀ i x,
        X.fee 1 (ell u) (.fin e) (f i - a e i) x ≤ (p.val : ℝ)⁻¹) ∧
      (∀ e, IsRep K e → ∀ i x j, X.chord (.fin e) x (z e j) ≤ (p.val : ℝ)⁻¹ →
        X.fee 1 (ell u) (.fin e) (f i - a e i) x ≤ (p.val : ℝ)⁻¹ ^ (m * X.e + 1)) ∧
      (∀ e, IsRep K e → ∀ i x,
        X.fee 1 (ell u) (.fin e) (f i - b e i) x ≤ (q.val : ℝ)⁻¹ ^ 2) := by
  have sm : ∀ f ∈ family u K m z R, X.SmallSec 1 (ell u) X.act K (u.X * R * ell u) f :=
    fun _ h => h.1
  choose f hf ha' hb' using fun i =>
    AV.round_pair (fun _ hg _ _ h => (hd hg).meter_transport h _ _) _ hs sm hpq
      (fun e => a e i) (fun e => b e i) (fun e => ha e i) (fun e => hb e i)
  have hp2 : (p.val : ℝ)⁻¹ ^ 2 ≤ (p.val : ℝ)⁻¹ := by money only [p.prop.one_le]
  refine ⟨f, fun i => (hf i).mono (round_bound hi hp hq hk hr),
    fun e he i x => ((ha' i e he).uniform sm x).trans hp2, ?_,
    fun e he i x => (hb' i e he).uniform sm x⟩
  intro e he i x j hx
  rw [pow_succ']
  refine le_trans (ha' i e he x (r := (p.val : ℝ)⁻¹ ^ (m * X.e)) (by positivity)
    (fun _ hg => hg.2 e j x hx)) ?_
  exact mul_le_mul_of_nonneg_right hp2 (by positivity)

lemma to_report {F : Amb} [NumberField F] (d : X.Defined F)
    (hle : F ≤ K) {C : ℝ} (hc : Volume.Bound X C)
    (hr : 1 ≤ R) (hs : X.sec 1 (ell u) ≤ Submodule.span ℂ (family u K m z R))
    {f : Fin X.g → X → ℂ}
    (hf : ∀ i, X.SmallSec 1 (ell u) X.act K (limit u R) (f i))
    (tr : X.Transverse (ell u) f) : Report d K u C R f := by
  refine hc.plain d hle (ell_pos u) (by money only [hr]) (hs.trans ?_) hf tr
  exact Submodule.span_mono fun _ h => h.1.mono (by money only [hr])

end SAV.Approx
