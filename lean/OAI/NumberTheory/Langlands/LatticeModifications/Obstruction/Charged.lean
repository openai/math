module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Cell

/-!
# Near-extremal padded variance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

section
variable {L : Type*} [CompleteLattice L] [Ranked L]
    {d : L → ℝ} {c : ℝ}

lemma Regular.gross_zero (h : Regular d c) : gross d 0 = 0 := by
  have hz : (fun t => d ((0 : Score L).ge t) - if t ≤ 0 then d ⊤ else 0) =
      fun _ => 0 := by
    ext t
    rw [Score.zero_def, Score.ge_constant]
    split <;> simp [h.bot]
  rw [gross, collect, hz]
  simp

lemma Regular.earn_zero [CutOK L] (h : Regular d c) : earn d 0 0 = 0 := by
  simp [earn,h.gross_zero]

end

namespace Block
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    {W : Backstage C M} {f : TFun C D}
variable {I K : Type} [Fintype I] [Fintype K]
    {X : Block W f I} {Y : Block W f K}
    {R : ℝ} {d : I → M → ℝ} {g : K → M → ℝ}
variable {μ V ε : ℝ}

/-- Padded block where the uniform variance bound is nearly sharp. -/
structure Charged (X : Block W f I) (d : I → M → ℝ) (R μ V ε : ℝ) : Prop
    extends X.Steady d R μ V where
  sharp : ∃ G : Score (Sb X.out), G.L2 ∧
    V/2 - ε^2/2 ≤ earn (center (X.fees d R) μ) 0 G

lemma Charged.move {σ} (h : X.Charged d R μ V ε)
    (e : X.Wire Y σ) (hd : ∀ i, d i = g (σ i)) :
    Y.Charged g R μ V ε := by
  obtain ⟨G,hg,w⟩ := h.sharp
  refine ⟨h.toSteady.move e hd, _, hg.mapScore e.out.rankHom, w.trans ?_⟩
  simpa using ((h.fee_wire e hd).center μ).earn_le (by simp) hg.l1 0


variable [TensorMeasured D]

lemma Steady.charge (h : X.Steady d R μ V) (hp : 0 < ε) :
    ∃ (c : Cell f), ∃ v ≤ V, (X.pad c.stage).Charged d R μ v ε := by
  let S : Set ℝ := {r | ∃ (c : Cell f) (G : Score (Sb (X.pad c.stage).out)), G.L2 ∧
    earn (center ((X.pad c.stage).fees d R) μ) 0 G = r}
  have h0 : 0 ∈ S := ⟨.unit _,0,Score.bounded_zero.l2,
    ((h.pad _).regular.center _).earn_zero⟩
  have ne := Set.nonempty_of_mem h0
  have ub : V / 2 ∈ upperBounds S := by
    rintro _ ⟨c,G,hg,rfl⟩
    exact (h.padded _).bound G hg
  have bdd : BddAbove S := ⟨_,ub⟩
  have nn := le_csSup bdd h0
  have k : X.Steady d R μ (2 * sSup S) := by
    refine ⟨h.toFair,by positivity,fun Z => ⟨(h.padded Z).mean, fun G hg => ?_⟩⟩
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rcases ((len D).nonneg Z.out).eq_or_lt with z|p
    · have u : rk (⊤ : Sb (X.pad Z).out) = 0 := by
        rw [Sb.rk_top]
        exact (len_tObj Z.out X.out).trans (by rw [← z, zero_mul])
      rw [earn_of_zero u]
      exact nn
    · exact le_csSup bdd ⟨⟨Z,p⟩,G,hg,rfl⟩
  obtain ⟨_,⟨c,G,hg,rfl⟩,hw⟩ := exists_lt_of_lt_csSup ne
    (sub_lt_self _ (by positivity : 0 < ε^2/2))
  exact ⟨c, _, by linarith only [csSup_le ne ub], k.pad c.stage, G,hg,by linarith only [hw]⟩


lemma Steady.charge_right (h : X.Steady d R μ V) (hp : 0 < ε) :
    ∃ (c : Cell f), ∃ v ≤ V, (X.right c.stage).Charged d R μ v ε := by
  obtain ⟨c,v,l,g⟩ := h.charge hp
  exact ⟨c,v,l,g.move (X.braid _) (fun _ => rfl)⟩

end Block
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
