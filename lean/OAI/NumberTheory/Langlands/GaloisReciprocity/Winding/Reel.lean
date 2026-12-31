module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Strike
public import OAI.NumberTheory.Langlands.Row.RowQuilt
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Clipped strikes give invariant joint score

A strike path restricted to a window, with levels padded
above and below, quilted with clipped shifts of markers. Thus
a gate preserving each (marker × auxiliary) as well as
(0 × auxiliary) preserves (windowed × auxiliary).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price
open scoped RankMetric

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : Arith} [R.Coherent]
    (X Y : Row R.B) {Z : Row R.B}
    {P : Profile G → X.bdl.Cut} {L : ℝ} (I : FBand L)
    (M : G → R.generic Y) {c : G → ℝ} {r w κ : ℝ}

lemma strike_reel (hs : IsSlots X.bdl r w P)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hw : (coat I c).mass ≤ w)
    {k : R.generic Z} {e : (Y*Z).Iso (Y*Z)}
    (hz : R.generic.act e (R.generic.mul 0 k) = R.generic.mul 0 k)
    (hm : ∀ i, R.generic.act e (R.generic.mul (M i) k) = R.generic.mul (M i) k)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ f : R.generic (X*Y), ((X*Y).toScore f).toScore.InRange 0 (b-a) ∧
      (∀ z ∈ Set.Ioc a b, (X*Y).test f (z-a) =
        ⨆ i, strike X.bdl Y.bdl P I (fun j => Y.toScore (M j)) c κ z i) ∧
      let joint := R.generic.act (.mulAssoc ..) (R.generic.mul f k)
      R.generic.act ((Row.Iso.refl X).mul e) joint = joint := by
  let path (t : ℝ) : (X*Y).bdl.Cut :=
    ⨆ i, strike X.bdl Y.bdl P I (fun j => Y.toScore (M j)) c κ (t+a) i
  have p : Antitone path :=
    fun _ _ h => iSup_mono (strike_antitone hs hc hκ (by gcongr))
  have q : Continuous path :=
    (strike_continuous hs hc hκ hw).comp (continuous_id.add continuous_const)
  obtain ⟨f,hr,hf⟩ := Row.exists_reel p q (sub_nonneg.mpr hab)
  refine ⟨f,hr,fun z h => ?_, ?_⟩
  · rw [hf,ite_eq_right (sub_pos.mpr h.1).not_ge, ite_eq_left (by gcongr; exact h.2)]
    unfold path
    rw [sub_add_cancel]
  let u (j : G × ℝ) := P (stamp I j.1 (clip c κ a j.1 j.2))
  let y (j : G × ℝ) := shift (M j.1) (-j.2)
  refine Row.reel_fixed (u := u) (y := y) hf ?_ hz ?_
  · intro t
    rw [iSup_prod]
    refine iSup_congr fun i => ?_
    unfold strike pieces piece IndepPair.wound
    rw [← (Equiv.addLeft t).iSup_comp]
    refine iSup_congr fun v => ?_
    have eq : clip c κ (t+a) i (t+v) = clip c κ a i v := by
      unfold clip sel; rw [add_sub_add_left_eq_sub]
    simp only [Equiv.coe_addLeft,eq]
    unfold y
    rw [Row.test_shift,sub_neg_eq_add]
    rfl
  · intro j
    unfold y
    rw [LMS.shift_mul,LMS.act_shift,hm]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
