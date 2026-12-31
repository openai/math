module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Additivity
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Solvent
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Fine

/-!
# Width accuracy even for mixed words

Use the premium bounds from solvency (ignoring grain size restrictions,
so the Tune doesn't matter). Measure directly in the unscaled chip labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme

open Supply Vacuum Finset Filter

/-- Unscaled effective width minus nominal. -/
def bias (S : Scheme) (d : Draft) (A : Tokens) (c : Col) : ℝ :=
  width (S.base d A) c - S.debit d A c - A.width c

variable {S : Scheme} {d : Draft} {T : Tray}

private lemma bias_sum (A : Tokens) (c) : S.bias d A c = ∑ t ∈ A, S.bias d {t} c := by
  simp only [bias, Tokens.width]
  rw [width_sum, debit_sum, Rat.cast_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  simp

private lemma bias_one_bound {ξ : ℝ} {m : Tune} (h : S.Legible d T)
    (p : S.Solvency d T 1 1 ξ m) {t : Token}
    (a : t ∈ T.kit.tokens) (c) (f : Frugal d T ξ) :
    0 ≤ S.bias d {t} c ∧ S.bias d {t} c ≤ levy d T ξ t + thin t.addr.n := by
  have pos : 0 ≤ (thin t.addr.n : ℝ) := Rat.cast_nonneg.mpr (thin_pos _).le
  have pos' : 0 ≤ levy d T ξ t := f.pos_levy.le
  rw [bias, Tokens.width, sum_singleton]
  by_cases dry : t.Dry
  · rw [base_one, paid_dry _ _ dry, width, Badges.width, sum_singleton, debit,
      dust_one, grains_dry _ _ dry, sum_empty, sub_zero]
    constructor
    · exact sub_nonneg.mpr (Rat.cast_le.mpr (dry.lower c))
    · apply le_add_of_nonneg_of_le pos'
      exact_mod_cast sub_le_iff_le_add'.mpr (dry.upper c)
  · rw [Token.Dry] at dry
    push Not at dry
    obtain ⟨F, eq⟩ := dry
    have q : S.Parcel d T t F := ⟨h, a, eq⟩
    rw [q.base, q.charge, q.nominal, ray, ray]
    split
    · have s := p _ q.slot _ rfl (eq.trans (congrArg _ q.shape))
      have e : (S.stroke d t).foot - (S.stroke d t).debit - -1 = S.premium d t := by
        rw [premium]; ring
      rw [e]
      exact ⟨s.pos.le, le_add_of_le_of_nonneg s.small pos⟩
    · rw [sub_zero, sub_zero]
      exact ⟨le_rfl, add_nonneg pos' pos⟩

lemma Choir.bias_bounds {I : Type} {U : UFrame I} {D : Deck U} {τ : Tempo U}
    (v : S.Choir D τ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in U.f, let d := τ.design.seq i
      ∀ A ⊆ (D.tray i).kit.tokens, ∀ c, 0 ≤ S.bias d A c ∧ S.bias d A c ≤ ε := by
  let m : Tune := ⟨1, by decide, fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ => 1,
    fun _ _ _ _ _ _ => ⟨one_pos, one_pos, one_pos⟩⟩
  filter_upwards [v.legible, v.ae_frugal (half_pos e),
    v.solvency m one_pos one_pos (half_pos e),
    v.valid.slack.eventually (gt_mem_nhds (half_pos e))] with i h f p s _ A a c
  rw [bias_sum]
  refine ⟨sum_nonneg (fun _ x => (bias_one_bound h p (a x) c f).1), ?_⟩
  refine (sum_le_sum (fun _ x => (bias_one_bound h p (a x) c f).2)).trans ?_
  rw [sum_add_distrib, ← Rat.cast_sum, ← Tokens.slack]
  exact (add_le_add (f.total a)
    ((Rat.cast_le.mpr (Tokens.slack_mono a)).trans s.le)).trans_eq (add_halves ε)

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme
