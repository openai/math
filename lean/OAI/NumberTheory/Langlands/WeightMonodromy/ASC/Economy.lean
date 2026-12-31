module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Resonance
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Wiring
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-!
# Residue and the economy of a sensor

If the noise length divides the phase modulus, the phase-plus-noise
reading reveals a complete Remainder modulo the noise length.
This tag opposes the cold-noise tag as desired.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

theorem finEquiv_apply {n : ℕ} [NeZero n] (x : Fin n) :
    ZMod.finEquiv n x = (x.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    let y := ZMod.finEquiv (n+1) x
    exact (ZMod.natCast_zmod_val y).symm

namespace Recipe

variable {G I : Type} (R : Recipe G I) (i : I)

section

variable (hd : R.L i ∣ R.Q)

/-- Reduction from phase alphabet to noise alphabet. -/
def lower : (R.Phase i) →+ (R.Noise i) where
  toFun p j := (ZMod.finEquiv _).symm (ZMod.castHom hd _ (p j))
  map_zero' := by
    funext j
    change (ZMod.finEquiv (R.L i)).symm (ZMod.castHom hd _ 0) = 0
    rw [map_zero, map_zero]
  map_add' x y := by
    funext j
    change (ZMod.finEquiv (R.L i)).symm (ZMod.castHom hd _ (x j + y j)) = _
    rw [map_add, map_add]
    rfl

@[simp] theorem lower_embedNoise (n : R.Noise i) :
    R.lower i hd (R.embedNoise i n) = n := by
  funext j
  change (ZMod.finEquiv _).symm (ZMod.castHom hd _ ((n j).val : ZMod R.Q)) = _
  rw [map_natCast, ← finEquiv_apply, RingEquiv.symm_apply_apply]

private def down : Port (R.Noise i) (R.Phase i) where
  get := R.lower i hd
  put p n := p - R.embedNoise i (R.lower i hd p) + R.embedNoise i n
  get_put _ _ := by rw [map_add, map_sub, lower_embedNoise, lower_embedNoise, sub_self, zero_add]
  put_get _ := by simp
  put_put _ _ _ := by
    rw [map_add, map_sub, lower_embedNoise, lower_embedNoise, sub_self, zero_add, add_sub_cancel_right]

private def remainder : Port (R.Noise i) (R.Cell i) where
  get x := x.2 + R.lower i hd x.1
  put x n := (x.1, n - R.lower i hd x.1)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

private theorem remainder_get (x : R.Cell i) :
    (remainder R i hd).get x = ((down R i hd).trans (R.sense i)).get x := by
  change _ + _ = R.lower i hd (x.1 + R.embedNoise i x.2)
  rw [map_add, lower_embedNoise, add_comm]

private theorem remainder_orbit (x y : R.Cell i) :
    (remainder R i hd).Orbit x y ↔ x.1 = y.1 := by
  change (x.1, y.2 + R.lower i hd y.1 - R.lower i hd x.1) = y ↔ _
  constructor
  · intro h; have e := congrArg Prod.fst h; exact e
  · intro h; rw [h, add_sub_cancel_right]; rfl

end

variable {S : Static} {C : Climate S} (hc : C.Valid)
include hc

theorem consumes_sense (hd : R.L i ∣ R.Q) {t : ℝ} (ht : 0 ≤ t) :
    Consumes C (R.sense i) (.right _ _) t := by
  apply Consumes.by_residue hc (down R i hd)

  rw [hc.tag_eq_hot (q := remainder R i hd) ht,
    hc.tag_eq_cold (p := .right _ _) (q := remainder R i hd) (neg_nonpos.mpr ht),
    ← hc.tag_add, neg_add_cancel, hc.tag_zero]
  · intro x y; rw [Port.orbit_right, remainder_orbit]
  · intro x y; rw [remainder_get, remainder_get]

/-- Predicted squared size/fee of the sensor. -/
def quota : ℝ :=
  sizeAt R.theta (R.Phase i) - sizeAt R.theta (R.Noise i)

omit hc in
theorem quota_eq :
    R.quota i = R.theta^2 * R.d i * (Real.log R.Q - Real.log (R.L i)) := by
  have hp : Nat.card (R.Phase i) = R.Q ^ R.d i := by
    change Nat.card (Fin (R.d i) → ZMod R.Q) = _
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have hn : Nat.card (R.Noise i) = R.L i ^ R.d i := by
    change Nat.card (Fin (R.d i) → Fin (R.L i)) = _
    simp [Nat.card_eq_fintype_card]
  rw [quota, sizeAt, sizeAt, hp, hn, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring

theorem ringlet_bound (hd : R.L i ∣ R.Q) (ht : 0 ≤ R.theta) :
    dist (R.ringlet C i) 0 ^ 2 ≤ R.quota i :=
  ((R.consumes_sense i hc hd ht).rebate hc).1

section

attribute [local implicit_reducible] Stock.full

theorem y_hot [EN.PredictionResults] [Finite I] (hd : R.L i ∣ R.Q) (ht : 0 ≤ R.theta)
    (h : G) :
    -(3/2 * R.quota i) ≤
      ((R.palette C).y i h).pair (C.tag R.hot (-R.theta)) := by
  have hy := (R.consumes_sense i hc hd ht).trans (R.listen i h)
  rw [R.noise_listen] at hy

  have ha : R.hot.Apart (R.noise i) :=
    (((Port.apart _ _).pre_left _).pre_right _).pre_right _
  rw [← Score2.pairing_eq]
  exact hy.outer hc ht ha

end

/-- Sensor recovers in any alphabet with shifted cell signal, if a tag
is apart from the noise and can be predicted from the phase-plus-noise
reading. -/
theorem pickup_recover [EN.PredictionResults]
    (hd : R.L i ∣ R.Q) (ht : 0 ≤ R.theta)
    {A D : Alphabet} [AddCommGroup D] (e : A → R.Phase i)
    (q : Port D (A.prod (R.Cell i)))
    (a : q.Apart ((Port.right (R.Phase i) (R.Noise i)).trans (.right _ _)))
    (f : R.Phase i → D) :
    dist (S.run (R.pickup i A e) (R.ringlet C i)) (C.tag q R.theta) ^ 2 ≤
      (R.quota i - sizeAt R.theta D) +
        4 * R.theta^2 * (FinLaw.unif (A.prod (R.Cell i))).entropy
          (fun x => q.get x - f ((x.2.1 + e x.1) + R.embedNoise i x.2.2)) := by
  have hy := (R.consumes_sense i hc hd ht).trans (R.pickup i A e)
  rw [ringlet, run_resonant]
  rw [noise_pickup] at hy ⊢
  exact hy.recover hc ht q a f

end Recipe
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
