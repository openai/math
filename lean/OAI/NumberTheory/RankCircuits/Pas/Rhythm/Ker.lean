module
public import OAI.NumberTheory.RankCircuits.Pas.Rhythm.Tag
public import OAI.NumberTheory.RankCircuits.Freeze.Keys
public import OAI.NumberTheory.RankCircuits.EC.Guard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open EC
open Igneous.Freeze.Keys (Pad gauge pad join)

variable {E : Env} (J : Job E) {p : Nat.Primes}

/-- Input: Frobenius polynomial kills modulo p. -/
structure Cycle (p : Nat.Primes) : Prop where
  test : J.Test p
  clean : Unram J.K p
  small (w : FinEmb J.K p) {P : Pt} : P ∈ J.main →
    let π := frobeniusAt w
    E.rho (.fin (J.fin w))
      ((p.val : ℤ) • P + (- E.tr p) • E.auto (J.act π) P + E.auto (J.act (π*π)) P)
      ≤ (p.val : ℝ)⁻¹

abbrev Labels (E : Env) := Fin E.r → Z

def countD (E : Env) (p : Nat.Primes) : ℤ := (p.val : ℤ) - E.tr p + 1

def InKey (y : Labels E) : Prop := ∀ i, pr (y i) ∈ E.level J.d

def lag (w : FinEmb J.K p) (P : Pt) : Grid J.d :=
  let π := frobeniusAt w
  (-E.tr p) • J.drift π P + J.drift (π*π) P


def correction (y : Labels E) (w : FinEmb J.K p) : Pad J :=
  fun i => lag J w (pr (y i))

namespace Cycle
variable {J} (h : Cycle J p)
include h

lemma grid_kill (w : FinEmb J.K p) (x : Grid J.d) :
    let π := frobeniusAt w
    (p.val : ℤ) • x + (-E.tr p) • J.strain π x + J.strain (π*π) x = 0 := by
  dsimp only
  apply Subtype.ext
  rw [AddSubgroup.coe_zero]
  refine (J.reduce_grid_ne h.test.1 h.test.good (J.fin w)
    (grid_mono (J.d_dvd.trans J.main_dvd) (Subtype.prop _))).mp ?_
  by_contra H
  rw [← ne_eq,h.test.good.reduce_ne] at H
  simp only [AddSubgroup.coe_add,AddSubgroup.coe_zsmul,J.coe_strain] at H
  exact ((h.small w (J.grid_main x)).trans_lt
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt))).ne H

lemma lag_small (w : FinEmb J.K p) {P : Pt} (hP : P ∈ E.level J.d) :
    E.rho (.fin (J.fin w)) (countD E p • P + (lag J w P).val) ≤
      (p.val : ℝ)⁻¹ := by
  simp only [lag, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, J.drift_val _ hP,
    countD, add_smul, one_smul, sub_smul, smul_sub]
  convert h.small w (E.level_mono J.d_dvd hP) using 2
  rw [neg_smul, neg_smul]; abel


lemma drift_relation (w : FinEmb J.K p) {P : Pt} (hP : P ∈ E.level J.d)
    (τ : J.Gal) :
    let π := frobeniusAt w
    (p.val : ℤ) • J.drift τ P + (-E.tr p) • J.drift (π*τ) P +
      J.drift (π*π*τ) P = lag J w P := by
  dsimp only
  rw [J.drift_mul _ τ hP,J.drift_mul _ τ hP, smul_add]
  conv_rhs => rw [← zero_add (lag ..), ← h.grid_kill w (J.drift τ P)]
  dsimp only [lag]
  abel

lemma strained_relation (w : FinEmb J.K p) (x : Grid J.d) (τ : J.Gal) :
    let π := frobeniusAt w
    (p.val : ℤ) • J.strain τ x + (-E.tr p) • J.strain (π*τ) x +
      J.strain (π*π*τ) x = 0 := by
  dsimp only
  rw [J.strain_mul _ τ, J.strain_mul _ τ]
  exact h.grid_kill w (J.strain τ x)

lemma gauge_relation [PlaceAPI] {y} (hy : InKey J y) (v : FinEmb J.K p)
    (σ : J.Gal) (j : ℤ) :
    (p.val : ℤ) • gauge J y (tag v j σ) +
      (-E.tr p) • gauge J y (tag v (j+1) σ) +
      gauge J y (tag v (j+2) σ) =
    join J (correction J y (verticalAt v σ)) 0 := by
  unfold Igneous.Freeze.Keys.gauge
  rw [show j+2=j+1+1 by ring,
    inv_tag_step _ (j+1) σ h.clean, inv_tag_step _ j σ h.clean,
    ← mul_assoc]
  funext b
  cases b with
  | inl i => exact h.drift_relation _ (hy i) _
  | inr i => exact h.strained_relation ..

lemma correction_prime [PlaceAPI] {w w' : FinEmb J.K p} (he : SamePrime w w') (y : Labels E) :
    correction J y w = correction J y w' := by
  unfold correction lag
  rw [he.frob h.clean]

end Cycle
end OAI.NumberTheory.RankCircuits.Pas
