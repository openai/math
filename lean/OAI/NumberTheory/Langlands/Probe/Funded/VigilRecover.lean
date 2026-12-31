module

public import OAI.NumberTheory.Langlands.Probe.Gauge
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.PriceCuts

/-! Three immediate recovery inequalities for funded evaluations on probes. -/

public section

namespace OAI.NumberTheory.Langlands.Probe.Funded

open CategoryTheory

variable {σ : Type} [Fintype σ]
    {d : σ → ℕ} {u : σ → ℂ} {B : Gauge σ}
    {C A : TriCat.{0}}
    {Γ : (σ → ℚ) → C ⥤ A} {P : Price A} {V : Price C}
    (f : Funded d B Γ P V u) {x : σ → ℝ} {r δ : ℝ}
    (hr : 0 < r) (hd : 0 < δ)

include f hr hd

lemma recover_band {l h : ℝ} {X : C}
    (band : ∀ t ∈ B.tests u x r δ, P.Ioc l h ((Γ t).obj X)) :
    V.Ioc (l - (left d u x + δ)) (h + (right d u x + δ)) X := by
  constructor
  · rw [(V.cut _ _).high_iff, ← V.mass_eq_zero_iff]
    refine le_antisymm ?_ (V.mass_nonneg _)
    refine le_trans (f.recover_lower x hr hd X l le_rfl ?_) (mul_zero _).le
    exact fun t i =>
      (P.mass_eq_zero_iff.mpr (P.lower_zero (band t i).1)).le
  · rw [(V.cut _ _).low_iff, ← V.mass_eq_zero_iff]
    refine le_antisymm ?_ (V.mass_nonneg _)
    refine le_trans (f.recover_upper x hr hd X h le_rfl ?_) (mul_zero _).le
    exact fun t i =>
      (P.mass_eq_zero_iff.mpr (P.upper_zero (band t i).2)).le

lemma recover_total {X : C} {e : ℝ} (he : 0 ≤ e)
    (b : ∀ t ∈ B.tests u x r δ, P.mass ((Γ t).obj X) ≤ e) :
    V.mass X ≤ B.recover u x r δ * e := by
  obtain ⟨_,p,_,l⟩ := V.bounded X
  have h := f.recover_lower x hr hd X (p + (left d u x + δ)) he
    (fun t i => (P.mass_lower_le ..).trans (b t i))
  rwa [add_sub_cancel_right, V.mass_lower_low l] at h

lemma recover_arrow (k : ∀ t, TriCat.Exact (Γ t))
    {X Y : C} {a : X ⟶ Y} {e : ℝ} (he : 0 ≤ e)
    (b : ∀ t ∈ B.tests u x r δ, P.cost ((Γ t).map a) ≤ e) :
    V.cost a ≤ B.recover u x r δ * e :=
  f.recover_total hr hd he fun t i =>
    (P.mass_iso ((k t).coneObj a).some).ge.trans (b t i)

end OAI.NumberTheory.Langlands.Probe.Funded
