module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Wiring
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Resonance
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Stability of a noisy sensor

Measure movement due to phase shifts. Compare two modes of realizing
a shift: directly on the phase, or indirectly by a modest relabeling
of the noise (a "fidget"). Their effect on a sensor is close to the same,
up to the entropy of the discrepancy in readout. But the fidget can
also be compared to doing nothing: if the letter controlling the shifts
is among the heated tags, the direct phase shift does not change the
joint tag, hence the fidget is close to fixing it. Meanwhile, cooling
that control jointly with the noise gives a fidget-invariant tag. And the
heat/cool of the control can be canceled in the absence of shifts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Recipe

open GaloisReciprocity Lab

variable {S : Static}

section

variable {A B : Alphabet}

private theorem contract (x y z : S.Flag A) :
    dist (x + z) (y + z) ≤ dist x y := by
  simpa only [Score2.coneAdd_eq, dist_self, add_zero] using dist_coneAdd_le x z y z

private theorem exchange (W : Port A A) (q r n a d : S.Flag A)
    (hn : S.run W n = n) (ha : S.run W a = a) (hd : S.run W d = d)
    (he : q + n = (a + q) + d)
    (hr : a + q = a + r) :
    dist (r + n) (q + n) ≤ 2 * dist (S.run W q) r := by

  rw [two_mul]
  apply (dist_triangle _ (S.run W (q + n)) _).trans
  apply add_le_add
  · rw [dist_comm, Rack.run_add, hn]
    exact contract ..
  · rw [he, Rack.run_add, hd, Rack.run_add, ha, hr]
    apply (contract ..).trans
    rw [add_comm a, add_comm a]
    exact contract ..

private theorem cancel (h c : S.Flag A) (q n : S.Flag B) (opp : h + c = 0) :
    let l := S.run (Port.left A B)
    let r := S.run (Port.right A B)
    r q + r n = (l h + r q) + (l c + r n) := by
  change _ = S.screen.adjoin h q + S.screen.adjoin c n
  rw [← S.screen.adjoin_add, opp, S.screen.zero_adjoin]
  exact (S.run_add _ q n).symm

end

variable {G I : Type} (R : Recipe G I) (i : I) (A : Alphabet)

def fidget (δ : A → R.Noise i) : Gate (A.prod (R.Cell i)) (A.prod (R.Cell i)) where
  toEquiv := {
    toFun x := (x.1, x.2.1, x.2.2 - δ x.1)
    invFun x := (x.1, x.2.1, x.2.2 + δ x.1)
    left_inv := by intro; simp
    right_inv := by intro; simp
  }
  isMap' := True.intro

theorem fidget_symm (δ : A → R.Noise i) (x : A.prod (R.Cell i)) :
    (R.fidget i A δ).symm x = (x.1, x.2.1, x.2.2 + δ x.1) := rfl

private abbrev letter : Port A (A.prod (R.Cell i)) := .left _ _
private abbrev sampler := (R.sense i).trans (.right A _)
private abbrev sampler' (e : A → R.Phase i) := (R.sense i).trans (R.pickup i A e)
private abbrev hum := (Port.right (R.Phase i) (R.Noise i)).trans (.right A _)

private theorem letter_hum : (letter R i A).Apart (hum R i A) :=
  (Port.apart _ _).pre_right _

private theorem orbit_joint (x y : A.prod (R.Cell i)) :
    (letter_hum R i A).pair.Orbit x y ↔ x.2.1 = y.2.1 := by
  change (y.1, x.2.1, y.2.2) = y ↔ _
  constructor
  · intro h
    have h' := congrArg (fun x : A.prod (R.Cell i) => x.2.1) h
    exact h'
  · intro h; rw [h]; rfl

private def pen (e : A → R.Phase i) : Port A (A.prod (R.Cell i)) where
  get x := x.1
  put x a := (a, x.2.1 + e x.1 - e a, x.2.2)
  get_put _ _ := rfl
  put_get _ := by simp
  put_put _ _ _ := by simp

private theorem pen_pickup (e : A → R.Phase i) :
    (pen R i A e).Apart (R.pickup i A e) := by
  intro x a c
  simp [pen]

variable {C : Climate S} (hc : C.Valid)
include hc

private theorem plus_letter (e : A → R.Phase i) {t : ℝ} (ht : 0 ≤ t) :
    C.tag (letter R i A) t + C.tag (sampler R i A) t =
      C.tag (letter R i A) t + C.tag (sampler' R i A e) t := by
  rw [← hc.tag_joint ((Port.apart _ _).pre_right (R.sense i)),
    hc.tag_eq_hot (p := letter R i A) (q := pen R i A e) ht (fun _ _ => Iff.rfl),
    ← hc.tag_joint ((pen_pickup R i A e).pre_right (R.sense i))]
  apply hc.tag_eq_hot ht
  intro x y
  simp only [Port.Apart.get_pair, Port.get_left, Port.get_trans, Port.get_right, get_sense,
    get_pickup]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr_right (fun hxy => ?_)
  rw [hxy, add_right_comm _ (e y.1), add_right_comm y.2.1 (e y.1), add_left_inj]

private theorem fidget_exchange (δ : A → R.Noise i) (e : A → R.Phase i) {t : ℝ} (ht : 0 ≤ t) :
    dist (C.tag (sampler' R i A e) t + C.tag (hum R i A) (-t))
        (C.tag (sampler R i A) t + C.tag (hum R i A) (-t)) ≤
      2 * dist (S.run (R.fidget i A δ).port (C.tag (sampler R i A) t))
        (C.tag (sampler' R i A e) t) := by
  apply exchange (a := C.tag (letter R i A) t)
    (d := C.tag (letter R i A) (-t) + C.tag (hum R i A) (-t))

  · rw [← C.tag_trans]
    apply hc.tag_eq_cold (neg_nonpos.mpr ht)
    intro x y
    simp [fidget_symm]
  · rw [← C.tag_trans]
    exact hc.tag_eq_hot ht (fun _ _ => Iff.rfl)
  · rw [← hc.tag_joint (letter_hum R i A), ← C.tag_trans]
    apply hc.tag_eq_cold (neg_nonpos.mpr ht)
    intro x y
    simp [orbit_joint, fidget_symm]
  · rw [sampler, hum, C.tag_trans, C.tag_trans]
    exact cancel (C.thermal A t) (C.thermal A (-t)) _ _
      (by rw [← hc.thermal_add, add_neg_cancel, hc.thermal_zero])
  · exact plus_letter R i A hc e ht

theorem fidget_bound [EN.PredictionResults]
    (δ : A → R.Noise i) (e : A → R.Phase i) (ht : 0 ≤ R.theta) :
    R.movement C i e ^ 2 ≤
      16 * R.theta^2 * (FinLaw.unif (A.prod (R.Cell i))).entropy
        (fun x => (R.embedNoise i x.2.2 + e x.1) - R.embedNoise i (x.2.2 + δ x.1)) := by
  have h := fidget_exchange R i A hc δ e ht
  rw [← C.tag_trans] at h
  rw [movement, ringlet, run_resonant, run_resonant, noise_pickup, resonant, resonant]
  apply le_trans (pow_le_pow_left₀ dist_nonneg
    ((contract ..).trans ((contract ..).trans h)) 2)
  have h₁ := tag_dist hc ht ((sampler R i A).trans (R.fidget i A δ).port) (sampler' R i A e)
  have eqn (x : A.prod (R.Cell i)) :
      (sampler' R i A e).get x - ((sampler R i A).trans (R.fidget i A δ).port).get x =
        (R.embedNoise i x.2.2 + e x.1) - R.embedNoise i (x.2.2 + δ x.1) := by
    simp only [sampler', sampler, Port.get_trans, get_pickup, get_sense, Port.get_right,
      Port.get_port, fidget_symm]
    abel
  simp only [eqn] at h₁
  linear_combination 4 * h₁

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Recipe
