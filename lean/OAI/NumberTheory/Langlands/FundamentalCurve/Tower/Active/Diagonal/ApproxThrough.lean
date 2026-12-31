module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
import OAI.NumberTheory.Langlands.Profile.UpperLSC

/-!
# Leakage approximations
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {e : T.Active y} {d : e.Diagonal}
    {i : J} {hi : i ≠ y} {A : T.Atlas} [A.Valid]

theorem Through.weaken {p b b' f : Profile T.K} {w : ℝ} {hw : 0 ≤ w}
    (h : d.Through i hi A p b f hw) (hb : b' ≤ b) :
    d.Through i hi A p b' f hw :=
  fun hr => (h hr).trans (sup_le_sup le_rfl
    (Bundle.dark_mono _ ((d.lines i hi).negative_anti hb) ((d.lines i hi).negative_le _)))

variable [SecondCountableTopology T.K] (d : e.Diagonal) [d.Good]

/-- For an *arbitrary* profile, exact leakage after arbitrarily
small erosion of target and enlargement of source profile. -/
theorem approx_through (i hi) (A : T.Atlas) [A.Valid] (p : Profile T.K)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ q b : Profile T.K, p ≤ q ∧ b ≤ p ∧ q.mass - b.mass ≤ ε ∧
      ∀ᶠ f in Profile.thin T.K,
        ∀ (w : ℝ) (_ : c ≤ w) (hw : 0 ≤ w), d.Through i hi A q b f hw := by
  obtain ⟨q, hp, hq, hl⟩ := p.exists_upper_lsc (half_pos he)
  obtain ⟨b, hle, hm, ht⟩ := d.leaks i hi A q
    (.of_forall (lowerSemicontinuous_iff.mp hl)) c hc _ (half_pos he)
  refine ⟨q, b ⊓ p, hp, inf_le_right, ?_, ht.mono fun _ hf w hcw hw =>
    (hf w hcw hw).weaken inf_le_left⟩
  linarith [Profile.mass_sup_add_mass_inf b p, Profile.mass_le_mass (sup_le hle hp)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal
