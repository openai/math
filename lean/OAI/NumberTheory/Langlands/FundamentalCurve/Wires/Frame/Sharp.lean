module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Apart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Physical sharpness of overlap implies price meet zero
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow Filter Topology Trop

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P} {s : Scores A d.R}
variable {R : Type} [CommRing R] [Algebra k R]


private def p (k : Type) [Field k] [Algebra k R] (u : Rˣ) := pair k u.val

private lemma meet (a : Price k R) (u v : Rˣ)
    (h : a (p k u) + a (p k v) - a (p k (u/v)) = 0) :
    a (p k u ⊓ p k v) ≤ 0 := by
  have d : p k (u/v) + prin k v ≤ p k u ⊔ p k v := by
    unfold p
    rw [pair_unit, pair_unit, pair_unit, div_eq_mul_inv, prin_mul, prin_inv,
      sup_add, add_assoc, neg_add_cancel, add_zero, zero_add]
    exact sup_le (le_sup_right.trans le_sup_right) (le_sup_right.trans le_sup_left)
  have e := a.mono (add_le_add (le_refl (p k u ⊓ p k v)) d)
  rw [inf_add_sup, map_add, map_add, map_add, a.prin_eq] at e
  linarith

variable {F : W.Frame d} [(s.meter k).Regular] [(s.meter k).Carries (s.meter k).height]

lemma Apart.meet {ρ : R →ₐ[k] d.R} (hr : ∀ x, s.rat (ρ x)) {u v : Rˣ}
    (h : F.Apart s (Units.map ρ u) (Units.map ρ v)) :
    (Reading.fixed ρ).price (s.meter k) (pair k u.val ⊓ pair k v.val) ≤ 0 := by
  have ok : (Reading.fixed ρ).OK (s.meter k) := Reading.ok_fixed hr
  have lim (u : Rˣ) := ok.prices_beta (s.meter k).height u.val u.isUnit
  apply Frame.meet
  rw [ok.price_eq,ok.price_eq,ok.price_eq]
  refine tendsto_nhds_unique (((lim u).add (lim v)).sub (lim _)) ?_

  have H := (F.apartRelation s).sharp h
  unfold Sharp at H
  rw [← map_div] at H
  simp only [Reading.dyadic, Reading.cost_fixed, map_pow, ← add_div, ← sub_div]
  exact H

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
