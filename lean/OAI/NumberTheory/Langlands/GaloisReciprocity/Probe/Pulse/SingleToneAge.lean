module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial
public import OAI.Analysis.Langlands.AgeBasic
import OAI.Analysis.Langlands.Age.Tile

/-!
# Pitch pulses as finite-label ages
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse

open Analysis.Langlands

open Set Age

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma patch {a b : ℝ} {I : Set ℝ} (hi : I ⊆ Ioc a b)
    (f : ℝ → ℝ) {s : Set ℝ} (hs : s.Finite)
    (hf : ∀ x ∈ I, ∀ y ∈ I, SameCell s x y → f x = f y) :
    ∃ u : Age G, ∀ z, z.1.toAdd ∈ I → u z = f z.1.toAdd := by
  induction s,hs using Set.Finite.induction_on generalizing I with
  | empty =>
    rcases I.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨0, fun _ h => h.elim⟩
    refine ⟨f x • (Tile.pitch_Ioc a b).flag,fun z hz => ?_⟩
    rw [Age.smul_apply, Tile.flag_mem (hz := hi hz), mul_one]
    exact hf x hx _ hz (fun _ h => h.elim)
  | @insert t s _ _ ih =>
    obtain ⟨u,hu⟩ := ih (I := I ∩ Iic t) (inter_subset_left.trans hi) (by
      intro x hx y hy hxy
      refine hf x hx.1 y hy.1 ?_
      rintro k (rfl|hk)
      · exact iff_of_true hx.2 hy.2
      · exact hxy k hk)

    obtain ⟨v,hv⟩ := ih (I := I ∩ Ioi t) (inter_subset_left.trans hi) (by
      intro x hx y hy hxy
      refine hf x hx.1 y hy.1 ?_
      rintro k (rfl|hk)
      · exact iff_of_false (not_le.mpr hx.2) (not_le.mpr hy.2)
      · exact hxy k hk)
    refine ⟨u.cut (Iic t) + v.cut (Ioi t),fun z hz => ?_⟩
    rw [Age.add_apply,cut_apply _ ordConnected_Iic,cut_apply _ ordConnected_Ioi]
    rcases le_or_gt z.1.toAdd t with h|h
    · simp [h,not_lt.mpr h,hu z ⟨hz,h⟩]
    · simp [h,not_le.mpr h,hv z ⟨hz,h⟩]

lemma Basic.plain_age {p : Pulse} (hp : p.Basic) :
    ∃ u : Age G, ∀ z, u z = p.a z.1.toAdd := by
  obtain ⟨s,hs,h⟩ := hp.step
  obtain ⟨u,hu⟩ := patch G (I := Ioc 0 p.D) (Subset.refl _) p.a hs
    (fun _ _ _ _ => h trivial trivial)
  refine ⟨u.cut (Ioc 0 p.D),fun z => ?_⟩
  rw [cut_apply _ ordConnected_Ioc]
  split
  next h => exact hu z h
  next h => exact (not_not.mp (fun hn => h (hp.support hn))).symm


open _root_.MeasureTheory Filter
open scoped Classical

variable {G} [DiscreteTopology G]



private lemma slice (u : Age G) (g : G) :
    ∃ v : Age G, ∀ z, v z = if z.2 = g then u z else 0 := by
  let w : G → ℝ := fun x => if x = g then 1 else 0
  have cw : Continuous w := continuous_of_discreteTopology
  have reg : Age.Regular (fun z : TimeGroup G => u.sig z * w z.2) := by
    refine ⟨u.regular.measurable.mul (cw.measurable.comp measurable_snd),
      u.regular.ae_cont.mono (fun z h => h.mul (cw.comp continuous_snd).continuousAt), ?_,?_⟩
    · obtain ⟨C,hc,h⟩ := u.regular.bound
      refine ⟨C,hc,fun z => le_trans ?_ (h z)⟩
      by_cases hz : z.2 = g <;> simp [w,hz]
    intro P
    obtain ⟨B,hb,h⟩ := u.regular.modulus P
    refine ⟨B,hb,fun t a s ht => le_trans ?_ (h t a s ht)⟩
    apply integral_mono_of_nonneg (.of_forall (fun _ => norm_nonneg _))
      (int_delta u.regular.integrable ..) (.of_forall _)
    intro z
    have pc : (P (Multiplicative.ofAdd t)).2 = 1 := by
      have cc : Continuous (fun t : ℝ => (P (Multiplicative.ofAdd t)).2) :=
        (continuous_snd.comp P.continuous).comp continuous_id'
      have := (isPreconnected_range cc).subsingleton (mem_range_self t) (mem_range_self (0:ℝ))
      simpa using this
    have : (Age.shift P t a s z).2 = z.2 := by
      cases s <;> simp [Age.shift,pc]
    dsimp only
    rw [this]
    by_cases hz : z.2 = g <;> simp [w,hz]
  let v := ofSig _ reg
  refine ⟨v,fun z => ?_⟩
  rw [v.apply_eq]
  simp only [v, sig_ofSig]
  by_cases hz : z.2 = g
  · simpa [w,hz] using (u.apply_eq z).symm
  · simp [w,hz]

lemma Basic.single_age {p : Pulse} (hp : p.Basic) (g : G) :
    ∃ v : Age G, ∀ z, v z = if z.2 = g then p.a z.1.toAdd else 0 := by
  obtain ⟨u,h⟩ := hp.plain_age G
  simpa only [h] using slice u g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
