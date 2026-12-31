module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Grades

/-!
# Pinned cell profit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]

section

variable {a b : L} (hab : a ≤ b) (D : Degree L) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)

include hℓ

lemma tilted_finite {x : L} (hx : D x ≠ ⊥) (c : L) :
    tilt D ℓ c x ≠ ⊥ := by
  rw [tilt_apply hℓ]
  exact EReal.add_ne_bot_iff.mpr ⟨hx, EReal.coe_ne_bot _⟩

lemma slice_tilt (ha : D a ≠ ⊥) (hb : D b ≠ ⊥) (c : RankIcc hab) :
    (tilt D ℓ c.val).slice hab (tilted_finite D hℓ ha _) (tilted_finite D hℓ hb _) =
      tilt (D.slice hab ha hb) ℓ c := by
  ext x
  rw [Degree.slice_apply, tilt_apply hℓ, tilt_apply hℓ, tilt_apply hℓ, Degree.slice_apply,
    inf_eq_left.mpr c.lower, RankIcc.rk_eq, RankIcc.val_inf]
  by_cases h : D x.val = ⊥
  · simp [h]
  · rw [← D.coe_rawD h, ← D.coe_rawD ha]
    simp only [← EReal.coe_add, ← EReal.coe_sub]
    congr 1; ring

end

variable {K : Kite M ι L} {n : ℕ} {G : FlagChain L n}

omit [Fintype ι] [CutOK L] in
lemma fee_eq (C : ∀ i, G.Cell i) (i x s ℓ U) :
    K.fee G C i x s ℓ U =
      K.hc G x i U + ℓ * rk (U ⊓ C i) - (s + ℓ/2)*rk U - ℓ/2 * rk (C i) := by
  rw [fee, hc, rdist_eq, eq_sub_of_add_eq (rk_sup_add_rk_inf U (C i))]
  ring

namespace Laws

variable (l : K.Laws) (hg : K.regular G) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
variable (C : ∀ i, G.Cell i) (i : Fin n) (x : M.Probe ι)

include l hg hℓ

private lemma pinned (s : ℝ) :
    let r := (tilt (piece G (K.h x) (l.hends hg x) i) ℓ (C i)).profit (s + ℓ/2) -
      ℓ/2 * rk (C i)
    IsLUB (Set.range (fun u : Subtype (K.valid G x i) => K.fee G C i x s ℓ u)) r := by
  have f := (l.fit hg x i).tilt hℓ (C i)
  dsimp only
  rw [f.profit]
  constructor
  · rintro _ ⟨u, rfl⟩
    dsimp only
    rw [fee_eq]
    exact sub_le_sub_right (f.isRaw.net_le u.property _) _
  · intro b hb
    exact sub_le_iff_le_add.mpr (f.isRaw.profit_le (fun u hu =>
      sub_le_iff_le_add.mp (by rw [← fee_eq]; exact hb ⟨⟨u, hu⟩, rfl⟩)))

lemma pin_profit (s : ℝ) :
    K.pin G C i x s ℓ =
      (tilt (piece G (K.h x) (l.hends hg x) i) ℓ (C i)).profit (s + ℓ/2) -
        ℓ/2 * rk (C i) :=
  (l.pinned hg hℓ C i x s).csSup_eq ⟨_, ⟨⊥, (l.fit hg x i).bot⟩, rfl⟩

lemma le_pin (s : ℝ) (U) (hU : K.valid G x i U) :
    K.fee G C i x s ℓ U ≤ K.pin G C i x s ℓ := by
  rw [l.pin_profit hg hℓ]
  exact (l.pinned hg hℓ C i x s).1 ⟨⟨U, hU⟩, rfl⟩

lemma pin_mid (s t : ℝ) :
    2*K.pin G C i x s ℓ ≤ K.pin G C i x (s+t) ℓ + K.pin G C i x (s-t) ℓ := by
  rw [l.pin_profit hg hℓ, ← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  apply (l.pinned hg hℓ C i x s).2
  rintro _ ⟨u, rfl⟩
  have h₁ := l.le_pin hg hℓ C i x (s+t) u u.property
  have h₂ := l.le_pin hg hℓ C i x (s-t) u u.property
  unfold fee at *
  linarith only [h₁, h₂]

end Laws
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
