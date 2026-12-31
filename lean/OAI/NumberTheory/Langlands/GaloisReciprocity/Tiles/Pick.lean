module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Draw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.GhostOps

/-!
# Drawing coupled panes, in ink

Exact payoff lower bound simultaneous with exact conservation of probe
scores, using the scale budgets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

variable [Scope] [Clock]

/-- Smaller range to use for probes. -/
def nib [Tick] : ℝ := Real.sqrt (Real.sqrt cap)

lemma nib_pos [Tick] : 0 < nib :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one cap_ge))

lemma nib_pow : ((glim nib)^2)^2 = rate := by
  rw [← glim_cap]
  pulse
  rw [nib,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (zero_le_one.trans cap_ge)]

lemma negligible_nib_inv : Negligible base (glim nib)⁻¹ := by
  have : 0 < glim nib := by pulse; exact nib_pos
  exact (negligible_inv this.ne').mpr fun h =>
    between.not_moderate (nib_pow ▸ (h.pow 2).pow 2)

private lemma ink_loss (q : ℝ) {c i : ∀ [Tick], ℝ} (hc : Moderate base (glim c))
    (hi : Negligible base (glim i ^ 2 / rate)) :
    ink (q * (i * (nib * (nib * (c / cap))))) = 0 := by
  apply ink_eq_zero.mpr
  rw [show glim (q * (i * (nib * (nib * (c / cap))))) =
        uf.std q * (glim c * (glim i / (glim nib)^2)) from ?_]
  · refine (limited_std q).moderate.mul_negligible (hc.mul_negligible (negligible_of_sq ?_))
    rwa [div_pow, nib_pow]
  pulse
  have hn : (nib^2)^2 = cap := by
    rw [nib,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (zero_le_one.trans cap_ge)]
  have := nib_pos
  rw [← hn]
  field_simp

variable {J : Type} [Fintype J] [Nonempty J]
  {L : ∀ [Tick], Mill} {A B : ∀ [Tick], Alphabet}
  {D : ∀ [Tick], Drum A} {s : Side}
  {T : ∀ [Tick], Texture L D s J}
  {C : ∀ [Tick], Climate L.S} {r : ∀ [Tick], Roster}
  {z : ∀ [Tick], L.F.board.Flag A}
  {P : ∀ [Tick], Palette D s J}
  {I : ∀ [Tick], Type} [∀ [Tick], Fintype I]

theorem Texture.pick [SortInput] (h : Often L.Works)
    (ready : Recipe.Ready (T.recipe C r)) (hz : Steam (T.recipe C r) z)
    (cal : Often (∀ i, P.Calibrates T (r.band i)))
    (q : ∀ [Tick], Port A B) (p : ∀ [Tick], I → Probe L.S B)
    (ht : Often (∀ t, (p t).test.InRange (-nib) nib))
    (hi : Negligible base ((glim fun [Tick] => (Nat.card I : ℝ))^2 / rate)) :
    let v : ∀ [Tick], L.F.board.Flag B := L.F.board.run q z
    ∃ d : ∀ [Tick], Draw T r P, Often d.Good ∧
      dot z z ≤ ink (d.value C z) ∧
      (Moderate base (ink (d.value C z)) →
        ∀ j (t : ∀ [Tick], I),
          ink ((p t).score ((d.whereAt j).flag v)) = ink ((p t).score v)) := by
  intro v
  obtain ⟨c,cm,hc⟩ := hz.fee
  let floor : ∀ [Tick], ℝ := (T.recipe C r).board (.refl A) z -
    (Nat.card J : ℝ) * (Nat.card I * (nib * (nib * (c / cap))))
  have hf : dot z z ≤ ink floor := by
    rw [ink_sub, ink_loss (i := fun [Tick] => (Nat.card I : ℝ)) _ cm hi, sub_zero]
    exact hz.self
  have hb : Often (∀ i, (r.band i).Good) :=
    often_forall.mpr fun i => (ready.bench i).good
  have ex : Often (∃ d : Draw T r P, d.Good ∧ floor ≤ d.value C z ∧
      ∀ j t, nib * (p t).spread v (d.shape j) ≤ d.value C z - floor) := by
    pulse [h,ready.good,hb,cal,ht,show Often (z.InRange (-cap) cap) from hz.fits,hc] with h g hb cal ht fits hc
    exact draw h g hb cal q p nib_pos.le ht ⟨_,_,fits⟩ (δ := c / cap)
      (by rw [div_mul_eq_mul_div,mul_div_assoc]; exact hc)
  obtain ⟨d,hd⟩ := ex.choose
  refine ⟨d, ?_, hf.trans (ink_le ?_), ?_⟩
  · pulse [hd] with h; exact h.1
  · pulse [hd] with h; exact h.2.1
  intro m j t
  let e : ∀ [Tick], ℝ := (p t).spread v (d.shape j)
  have mc : Moderate base (ink (nib * e)) := by
    apply m.of_le
    · apply ink_nonneg
      pulse
      exact mul_nonneg nib_pos.le (Probe.spread_nonneg ..)
    · refine le_trans (b := ink (d.value C z - floor)) (ink_le ?_) ?_
      · pulse [hd] with h; exact h.2.2 j t
      · rw [ink_sub]; exact sub_le_self _ ((power_nn z).trans hf)
  have ee : ink e = 0 := by
    rw [ink_eq_zero, show glim e = (glim nib)⁻¹ * glim (nib*e) by
      pulse; exact (inv_mul_cancel_left₀ nib_pos.ne' _).symm]
    exact negligible_nib_inv.mul_moderate (moderate_ink.mp mc)
  apply sub_eq_zero.mp
  rw [← ink_sub, ← abs_eq_zero, ← ink_abs]
  refine (ink_congr ?_).trans ee
  pulse [hd] with h
  unfold e Probe.spread
  rw [h.1.rank j, one_mul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
