module

public import OAI.NumberTheory.RankCircuits.PF.Books
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Interface

/-! Cooling: as temperature goes to zero, bounded distance families
yield trivial-valuation limits, also in archimedean case. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical


lemma cool {D ι : Type} [Fintype D] [Nonempty D]
    {v : AbsoluteValue K ℝ} {na : Bool} {k : ι → ℝ}
    (arch : na = false → ∀ n : ℕ, v n = n)
    (u : Ultrafilter ι) (p : ∀ i, QPrice D v na (k i))
    (hk : Tendsto k u (𝓝 0))
    (z : D) (hb : ∀ x, ∃ B, ∀ᶠ i in u.toFilter, (p i).dist z x ≤ B) :
    ∃ W : Finset D → ℝ, ∃ q : Price W (trivAV K),
      ∀ x y, Tendsto (fun i => (p i).dist x y) u (𝓝 (q.d x y)) := by
  choose B hB using hb
  let b := B z + ∑ x, B x
  have width : ∀ᶠ i in u.toFilter, (p i).width Finset.univ ≤ b := by
    filter_upwards [eventually_all.mpr hB] with i hi
    exact ((p i).width_le_star z _).trans
      (add_le_add (hi z) (Finset.sum_le_sum fun x _ => hi x))

  have entry (c : WithBot ℝ) :
      Tendsto (fun i => scaleBot (k i) c) u (𝓝 (scaleBot 0 c)) := by
    induction c with
    | bot => simp
    | coe x =>
      simp only [scaleBot_coe]
      exact (WithBot.isEmbedding_coe.continuous.tendsto _).comp (hk.mul_const x)
  let val {X : Type} [Finite X] (L : Layout D X) (T) :=
    limUnder u (fun i => (p i).val L T)

  have tend {X : Type} [Finite X] (L : Layout D X) (T) :
      Tendsto (fun i => (p i).val L T) u (𝓝 (val L T)) := by
    have cap (c) : ∀ᶠ i in u.toFilter, scaleBot (k i) c ≤ (↑(1:ℝ) : WithBot ℝ) :=
      (entry c).eventually (ge_mem_nhds (by
        induction c <;> simp [scaleBot]))
    have bv : ∀ᶠ i in u.toFilter, (p i).val L T ∈ Set.Icc ⊥ ((↑(1:ℝ):WithBot ℝ) + (↑(b * fmt X):WithBot ℝ)) := by
      filter_upwards [width,eventually_all.mpr fun x => cap (logBot (v (T x)))] with i hi e
      refine ⟨bot_le,?_⟩
      exact ((p i).val_le_of_entry_le Finset.univ_nonempty (by simp) e).trans
        (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi (fmt_nonneg _))))
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map _) (le_principal_iff.mpr bv)
    exact tendsto_nhds_limUnder ⟨y,hy⟩

  let Q : QPrice D v true 0 := {
    val
    val_eq_bot := by
      intro X _ L T
      constructor
      · intro h
        funext x
        have := le_of_tendsto_of_tendsto' (entry _) (tend L T) fun i => (p i).entry_le_val L T x
        simpa [h] using this
      · rintro rfl
        exact tendsto_nhds_unique (tend L _) (by simp)
    val_tmul := fun L N T U => tendsto_nhds_unique (tend ..)
      (by simpa only [QPrice.val_tmul] using (tend L T).add (tend N U))
    val_smul := fun L c T => tendsto_nhds_unique (tend ..)
      (by simpa only [QPrice.val_smul] using (entry (logBot (v c))).add (tend L T))
    mono_kernel := by
      intro X Y _ _ L M T U f hf hi h
      cases na
      · have a := arch rfl (Fintype.card Y + 1)
        have z0 : scaleBot 0 (logBot (v (Fintype.card Y + 1:ℕ))) = 0 := by
          rw [a, logBot_of_ne_zero (by positivity), scaleBot_coe, zero_mul, WithBot.coe_zero]
        rw [← zero_add (val L T), ← z0]
        refine le_of_tendsto_of_tendsto' (tend ..) ((entry _).add (tend ..)) (fun i => ?_)
        refine (p i).bounded_kernel _ hf (fun x => ColumnBound.false_iff.mpr ?_) h
        rw [a]
        exact (Finset.sum_le_sum (fun y _ => ColumnBound.true_iff.mp (hi x) y)).trans (by simp)
      · exact le_of_tendsto_of_tendsto' (tend ..) (tend ..) (fun i => (p i).mono_kernel hf hi h)
    binary := by
      intro _ _
      refine ⟨b*log 2, ?_⟩
      intro X _ L _ T U
      refine le_of_tendsto_of_tendsto (tend ..) (((tend L T).max (tend L U)).add_const _) ?_
      filter_upwards [width] with i hi
      exact ((p i).val_add_le (L := L) Finset.univ_nonempty (by simp) T U).trans
        (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi log2pos.le)))
  }
  have e (x) : scaleBot 0 (logBot (v x)) = logBot (trivAV K x) := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    rw [logBot_of_ne_zero (v.pos h).ne', scaleBot_coe]
    simp [trivAV,h]
  refine ⟨_, Q.toPrice (trivAV_ultra _) e, fun x y => ?_⟩
  have h := tend (Layout.wire x y Bool) (wire Bool K)
  change Tendsto _ _ (𝓝 (Q.val _ _)) at h
  simp only [QPrice.val_wire,Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat] at h
  have t : Tendsto (fun i => (p i).dist x y * log 2) u (𝓝 (Q.dist x y * log 2)) :=
    WithBot.isEmbedding_coe.tendsto_nhds_iff.mpr h
  change Tendsto _ _ (𝓝 (Q.dist x y))
  simpa [log2pos.ne'] using t.div_const (log 2)

end OAI.NumberTheory.RankCircuits.PF
