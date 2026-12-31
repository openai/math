module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Needle
import OAI.Combinatorics.Langlands.GapSup

/-!
# Authenticating sale baskets through physical assays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Basket

open Combinatorics.Langlands

variable (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y)
  (q : Gears) (A : Badges) (z : I → Badge → ℕ)

open Terrain

abbrev crate (D : Vox R p C) :=
  (land T t z).capsule (fun _ => D) q ⊤ A

/-- Bounded-budget arrays paying in viewport width units:
implementation (Capsule) item basket vs physical basket. -/
def Fair (σ : Sampler D l y) (v : Viewport U) (n : ℕ) (H B ε : ℝ) (i : I) : Prop :=
  let r := land T t z
  let c := crate T t q A z D
  ∀ (s : Finset (r.poses A i)) (h : r.poses A i → ℝ),
    (∀ x ∈ s, r.Allows A n i x ∧ h x ≤ H) →
    s.card * c.mass i ≤ B * c.unit i →
    ∀ d, Long (A.withZoom (z i)) d (v.W i) →
    let x := s.sup fun x => c.item v i x (h x)
    let y := s.sup fun x => σ.sample (T i) (A.withZoom (z i)) x d (v.W i) (v.width i * h x)
    gap x y ≤ ε * (v.width i * c.unit i) ∧
    gap y x ≤ ε * (v.width i * c.unit i)

lemma mass (i : I) :
    (crate T t q A z D).mass i = (A.withZoom (z i)).mass := by
  change (⊤ : Reserve).mass A (lens (z i)).micro * (T i).sched.weight A = _
  simp [Sigils.mass_withZoom, Schedule.weight]

theorem fair {σ : Sampler D l y} (hv : σ.Valid) (vr : (land T t z).Valid U A)
    (v : Viewport U) (n : ℕ) {H B ε : ℝ} (hH : 0 < H) (hB : 0 < B) (he : 0 < ε) :
    ∀ᶠ i in U.f, Fair U T t q A z σ v n H B ε i := by
  let δ := ε / (B * H)
  have hd := div_pos he (mul_pos hB hH)
  filter_upwards [hv vr n δ hd, v.wide H] with i close wide
  unfold Fair
  intro r c s h ok budget d long
  let w := A.withZoom (z i)
  let a := fun x => c.item v i x (h x)
  let b := fun x => σ.sample (T i) w x d (v.W i) (v.width i * h x)
  have pos := v.width_pos i
  let k := δ * w.mass * (v.width i * H)
  have one (x) (hx : x ∈ s) :
      gap (b x) (a x) ≤ k ∧ gap (a x) (b x) ≤ k := by
    obtain ⟨ok',le⟩ := ok x hx
    have low := mul_le_mul_of_nonneg_left le pos.le
    have arc := low.trans wide
    have fee := close (show w.forget.slots ⊆ A.slots by simp [w]) x
      ((land_allows ..).mp ok') _ _ _ (v.W_pos i) (v.W_pos i) arc arc d long
    erw [needle_eq _ _ _ arc] at fee
    have le' := mul_le_mul_of_nonneg_left (max_le low (mul_pos pos hH).le)
      (mul_pos hd w.mass_pos).le
    exact ⟨fee.1.trans le', fee.2.trans le'⟩
  have upper : (∑ _x ∈ s, k) ≤ ε * (v.width i * c.unit i) := by
    rw [Finset.sum_const,nsmul_eq_mul]
    calc
      _ = (s.card * c.mass i) * (δ * (v.width i * H)) := by
        rw [show c.mass i = w.mass from mass ..]
        dsimp only [k]
        ring
      _ ≤ (B * c.unit i) * (δ * (v.width i * H)) :=
        mul_le_mul_of_nonneg_right budget (mul_pos hd (mul_pos pos hH)).le
      _ = (δ * (B * H)) * (v.width i * c.unit i) := by ring
      _ = _ := by rw [show δ * (B * H) = ε from div_mul_cancel₀ _ (mul_pos hB hH).ne']
  exact ⟨(gap_sup s a b).trans ((Finset.sum_le_sum fun x hx => (one x hx).2).trans upper),
    (gap_sup s b a).trans ((Finset.sum_le_sum fun x hx => (one x hx).1).trans upper)⟩

end Basket
end OAI.NumberTheory.Langlands.LatticeModifications.OZero
