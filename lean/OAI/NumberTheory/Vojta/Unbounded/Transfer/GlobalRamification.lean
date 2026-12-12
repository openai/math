module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.ConjugateSequences
public import OAI.NumberTheory.Vojta.Unbounded.RamificationMean
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GlobalCost
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Global cost computation

Assume failure of the arithmetic inequality, and choose bad selectors
of charts. To each conjugate copy of the function field we associate
a cost function on spots, with *negative* integral.

The cost is minus log of the Jacobian, plus a price which accounts
for relative ramification and nonunit coordinates, truncated at primes not
marked. The truncation ensures density domination for transfer to the
measure on spots. The local computation will show that these very costs
work at every spot.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (penalty penalty_nonneg finiteSupport_penalty finiteSupport_log income)
open Filter Module Function OAI.NumberTheory.Transcendence.Arith

section Stage

variable {K I A : Type} [Field K] [NumberField K]
  {B : Type} [Field B] [NumberField B] [Algebra B K]

@[expose] public def price (v : Place K) (r : B) (x : I → K) : ℝ :=
  min (localCharge B v + penalty v x) |Real.log (v.abv (algebraMap B K r))|

public lemma price_nonneg (v : Place K) (r : B) (x : I → K) : 0 ≤ price v r x :=
  le_min (add_nonneg (localCharge_nonneg _ _) (penalty_nonneg _ _)) (abs_nonneg _)

private lemma price_support (r : B) (x : Place K → I → K) :
    HasFiniteSupport (fun v => price v r (x v)) :=
  eventually_cofinite.mp <| (Place.eventually_log (algebraMap B K r)).mono fun v hv =>
    le_antisymm ((min_le_right _ _).trans_eq (by rw [hv, abs_zero])) (price_nonneg _ _ _)

private def net (r : B) (f : A → I → K) (J : A → K) (sel : Place K → A) (v : Place K) : ℝ :=
  price v r (f (sel v)) - Real.log (v.abv (J (sel v)))

private lemma cost_le [Finite A] [Finite I] {N : Type} [Field N] [NumberField N]
    (e : K →+* N) (r : B) (f : A → I → K) (hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (sel : Place K → A) :
    (∑ᶠ v : Place N, v.weight * net r f J sel (v.comap e)) + income f J sel ≤
      charge B K := by
  have hs : HasFiniteSupport (net r f J sel) :=
    (price_support r (fun v => f (sel v))).sub (finiteSupport_log J sel)
  have hc : HasFiniteSupport (fun v : Place K => v.weight * net r f J sel v) :=
    hs.mul_right _
  have hi : HasFiniteSupport (fun v : Place K =>
      v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))) :=
    ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel)).mul_right _
  rw [Place.weighted_comap e hs, income, ← finsum_add_distrib hc hi]
  rw [charge_eq_mean, Gauge.mean_place]
  refine finsum_le_finsum (hc.add hi) ((finiteSupport_localCharge B K).mul_right _) ?_
  intro v
  dsimp only
  rw [← mul_add, net, sub_add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (min_le_left _ _)) v.weight_pos.le

end Stage

namespace Witness

open MeasureTheory Topology
open ArithmeticLimit (Controlled)

variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  {B : ι → Type} [∀ i, Field (B i)] [∀ i, NumberField (B i)] [∀ i, Algebra (B i) (F i)]
  (W : Witness B u eval H x)

public abbrev Site := Σ i, Place (W.N i)

include W in
public lemma eventual_eval_ne {y : K} (hy : y ≠ 0) :
    ∀ᶠ i in u, eval y i ≠ 0 := by
  have h : W.φ (W.θ 1 y) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hy)
  rw [← W.rep_θ, Ultrafield.mk_ne_zero] at h
  exact h.mono fun _ hi => (map_ne_zero _).mp hi

variable [∀ i, NumberField (F i)]

@[expose] public def down (g : W.G) (z : W.Site) : Place (F z.1) :=
  z.2.comap (W.emb g z.1).toRingHom

public lemma abv_down (g : W.G) (z : W.Site) (y : F z.1) :
    (W.down g z).abv y = z.2.abv (W.emb g z.1 y) :=
  Place.abv_comap ..

variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)

/-- Limit of normalized prices for a fixed tuple. -/
@[expose] public def Pays (v : ℓ.V) (g : W.G) (y : D → K) (p : ℝ) : Prop :=
  Tendsto (fun z : W.Site =>
    price (W.down g z) (W.r z.1) (fun j => eval (y j) z.1) / ℓ.scl z)
    (ℓ.spot v) (𝓝 p)

variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)

private def expense (z : W.Site) : ℝ :=
  net (W.r z.1) (fun a j => eval (f a j) z.1)
    (fun a => eval (J a) z.1) (sel z.1) (W.down g z)

private lemma control [Fintype A] : Controlled u ℓ.ρ (W.expense f J sel g) := by
  unfold expense net
  apply Controlled.sub
  · apply (ℓ.ctrl W.marker).mono
    refine .of_forall fun i v => ?_
    rw [abs_of_nonneg (price_nonneg _ _ _)]
    refine (min_le_right _ _).trans_eq ?_
    rw [abv_down, AlgHom.commutes]
  · simp_rw [abv_down]
    exact Controlled.select (fun a => ℓ.ctrl (W.rep_θ g (J a)))
      (fun z => sel z.1 (W.down g z))

private lemma expense_lim [Finite A] (v : ℓ.V) {c : ℝ}
    (hc : Tendsto (fun z => W.expense f J sel g z / ℓ.scl z) (ℓ.spot v) (𝓝 c)) :
    ∃ a, W.Pays ℓ v g (f a) (c + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  have ha : ∃ a, ∀ᶠ z : W.Site in ℓ.spot v, sel z.1 (W.down g z) = a :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, (hc.add (ℓ.val_lim v (W.rep_θ g (J a)))).congr' ?_⟩
  filter_upwards [ha] with z hz
  rw [expense, net, hz, abv_down, sub_div, sub_add_cancel]

variable [Fintype A] [Finite D]

public lemma negative (hf : ∀ a j, f a j ≠ 0)
    (h : Tendsto H u atTop) {ε : ℝ} (hε : 0 < ε)
    (bad : ∀ᶠ i in u, charge (B i) (F i) + ε * H i <
      income (fun a j => eval (f a j) i) (fun a => eval (J a) i) (sel i)) :
    ∃ C, Integrable C ℓ.G.μ ∧ (∫ v, C v ∂ℓ.G.μ) < 0 ∧
      ∀ v, ∃ a, W.Pays ℓ v g (f a) (C v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  obtain ⟨C, hint, hspot, hglobal⟩ := ℓ.integral (W.control ℓ f J sel g)
  refine ⟨C, hint, ?_, fun v => W.expense_lim ℓ f J sel g v (hspot v)⟩
  have hne : ∀ᶠ i in u, ∀ a j, eval (f a j) i ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => W.eventual_eval_ne (hf a j)
  refine lt_of_le_of_lt ?_ (neg_lt_zero.mpr hε)
  apply le_of_tendsto hglobal
  filter_upwards [hne, bad, h.eventually (eventually_gt_atTop 0)] with i hi hb hpos
  rw [div_le_iff₀ hpos, neg_mul]
  have hcost := cost_le (W.emb g i).toRingHom (W.r i) (fun a j => eval (f a j) i)
    hi (fun a => eval (J a) i) (sel i)
  exact (le_sub_iff_add_le.mpr hcost).trans <| by linarith only [hb]

end Witness

end OAI.NumberTheory.Vojta.Unbounded.Transfer
