module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Catenary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Payment

/-!
# Removing side noise in a payment

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith Price
open scoped RankMetric

variable {R : Arith} [R.Coherent] {K : GField} {b : ℝ} {I : FBand b}
    {r w κ : ℝ} {c : K.G → ℝ}

lemma strike_component_continuous {X A : R.Bundle} {P : Profile K.G → X.Cut}
    (hs : IsSlots X r w P) (M : K.G → Score2 A.Cut)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hw : (coat I c).mass ≤ w) (i : K.G) :
    Continuous (fun z => strike X A P I M c κ z i) := by
  let f z := strike X A P I M c κ z i
  have ha : Antitone f := fun _ _ h => strike_antitone hs hc hκ h i
  have hwi := (Profile.mass_le_mass (stamp_le_coat I c i)).trans hw
  have hr : Continuous (fun z => rk (f z)) := by
    have he z : rk (f z) =
        r * (I.len / Nat.card K.G) * (clipScore M hc hκ z i).mean := by
      unfold f
      rw [strike_eq hs hc hκ]
      exact rk_scorePiece hs hwi (clipScore_range ..)
    simp only [he]
    exact continuous_const.mul (clipScore_continuous_mean ..)
  change Continuous f
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_)
    (tendsto_iff_dist_tendsto_zero.mp (hr.tendsto x))
  wlog h : x ≤ y generalizing x y
  · rw [dist_comm,dist_comm (rk _)]
    exact this _ _ (not_le.mp h).le
  rw [dist_comm (rk _),Real.dist_eq]
  exact (rdist_of_le (ha h)).le.trans (le_abs_self _)

lemma strike_rk_match {X A B : R.Bundle} {P : Profile K.G → X.Cut}
    (hs : IsSlots X r w P)
    {M : K.G → Score2 A.Cut} {Q : K.G → Score2 B.Cut}
    (h : ∀ i, (M i).toScore.law = (Q i).toScore.law)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hw : (coat I c).mass ≤ w) (z) :
    rk (⨆ i, strike X A P I M c κ z i) = rk (⨆ i, strike X B P I Q c κ z i) := by
  rw [rk_strike hs hc hκ hw, rk_strike hs hc hκ hw]
  refine congrArg _ (Finset.sum_congr rfl (fun i _ => ?_))
  rw [(realizes_clip ..).mean,(realizes_clip ..).mean]
  have he : (M i).toScore.grid.law = (Q i).toScore.grid.law := h i
  rw [he]

variable {p : Nat.Primes} {v : R.Place} {s : Specialization v} [s.Good]
    [R.NeutralTensor] {X A B Z : Row R.B}
    {P : (K : GField) → Profile K.G → X.bdl.Cut}
    {m : K.G → R.generic A} {q : K.G → R.generic B}
    {n : R.generic Z} {g : (A * Z).Iso B}

lemma Shelf.pure (h : Shelf p s X.bdl w P)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hw : (coat I c).mass ≤ w)
    (hA : A.bdl.Neutral) (hZ : Z.bdl.Neutral) (hz : Z.dim = 1)
    (hl : ∀ i, (A.toScore (m i)).toScore.law = (B.toScore (q i)).toScore.law)
    (hn : Z.bdl.ClearRay (Z.toScore n))
    (he : ∀ i, c i ≠ 0 → Catenary g n (m i) (q i))
    {D} (hp : Payment s X.bdl B.bdl (P K) I (fun i => B.toScore (q i)) c κ D) :
    Payment s X.bdl A.bdl (P K) I (fun i => A.toScore (m i)) c κ D := by
  obtain ⟨j,hj,hc',hle⟩ := hp
  refine ⟨j,hj,hc',fun z => (hle z).trans ?_⟩
  gcongr
  obtain ⟨d,hd⟩ := h.lossFrame hA A.dim_pos hw
  have hs := h.slots K
  refine AddSlices.loss (X := X * A) (Y := X * B) (x := panel X A (P K) I m c κ)
    h.weight (panel_slice hs.slot_zero he)
    (h.reads .total (h.neutral.tensor hA) hZ (X * A).dim_pos Z.dim_pos (hn.grid hZ)) hz
    (strike_component_continuous hs _ hc hκ hw) (strike_rk_match hs hl hc hκ hw z)
    (d := d) ?_
  rw [panel,strike_eq hs hc hκ]
  exact (hd .total).captured (fun i => (clipScore_range ..).2)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
