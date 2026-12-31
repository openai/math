module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk.Quotes

/-! # Signed tariff extensions -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open PIT Supply Custodian Clerk
variable {S Λ : Type*} {f g : S → ℝ}

lemma Flat.small (h : Flat f) (p : 0 ≤ f) : SmallFee f := by
  obtain ⟨C, c⟩ := h
  exact ⟨p, Max.max C 0, le_max_right .., fun s ↦
    (le_abs_self _).trans ((c s).trans (le_max_left ..))⟩

lemma flat (h : SmallFee f) : Flat f := by
  obtain ⟨C,_,c⟩ := h.bound
  exact ⟨C, fun s ↦ by rw [abs_of_nonneg (h.nonneg s)]; exact c s⟩

lemma Flat.affordable (h : Flat f) : ∀ᶠ c in atTop, SmallFee (fun s ↦ f s + c) := by
  obtain ⟨C,b⟩ := h
  filter_upwards [eventually_ge_atTop C] with c hc
  exact ((show Flat f from ⟨_,b⟩).add (.const _)).small fun s ↦
    by change 0 ≤ f s + c; linarith [(abs_le.mp (b s)).1]

variable [Lattice Λ] [Ranked Λ] [BT Λ]

open Classical in
/-- Extension to fees paid on credit. -/
def wage (price : (S → ℝ) → Λ) (f : S → ℝ) : Λ :=
  if e : ∃ x, ∀ᶠ c in atTop, shift (price (fun s ↦ f s+c)) c = x then e.choose else price 0

namespace Wage
variable {I : Type} {M : Machine I} {p : Lamps M}
  {U : UFrame I} {h : Holders p} {d : Desk U h S}
  {x : Client M} {m : ℝ} {price : (S → ℝ) → Λ}
  (q : d.Quotes x m price)
include q

lemma pay {c : ℝ} (hf : SmallFee (fun s ↦ f s+c)) :
    wage price f = shift (price (fun s ↦ f s+c)) c := by
  have aux : ∀ᶠ r in atTop, shift (price (fun s ↦ f s+r)) r = shift (price (fun s ↦ f s+c)) c := by
    filter_upwards [eventually_ge_atTop c] with r hr
    rw [show (fun s ↦ f s+r) = (fun s ↦ f s+c+(r-c)) by ext; ring,
      q.move hf (sub_nonneg.mpr hr), shift_shift]
    congr 1
    ring
  unfold wage
  split
  next e =>
    obtain ⟨r,h₁,h₂⟩ := (e.choose_spec.and aux).exists
    exact h₁.symm.trans h₂
  next e => exact (e ⟨_,aux⟩).elim

lemma paid (hf : SmallFee f) : wage price f = price f := by
  simpa using pay (c := 0) (f := f) q (by simpa)

lemma shiftPay (hf : Flat f) (k : ℝ) :
    wage price (fun s ↦ f s+k) = shift (wage price f) (-k) := by
  obtain ⟨c,hc⟩ := (hf.add (.const k)).affordable.exists
  rw [pay q hc]
  simp only [add_assoc] at hc ⊢
  rw [pay q hc, shift_shift, show k+c + -k=c by ring]

lemma anti (hf : Flat f) (hg : Flat g) (le : f ≤ g) :
    wage price g ≤ wage price f := by
  obtain ⟨c,h₁,h₂⟩ := (hf.affordable.and hg.affordable).exists
  rw [pay q h₂, pay q h₁]
  exact shift_mono (q.anti h₁ h₂ (fun s ↦ by dsimp; gcongr; exact le s)) le_rfl

lemma high (hf : Flat f) (hg : Flat g) :
    wage price (fun s ↦ max (f s) (g s)) = wage price f ⊓ wage price g := by
  obtain ⟨c,h₁,h₂,h₃⟩ :=
    (hf.affordable.and (hg.affordable.and (hf.max hg).affordable)).exists
  rw [pay q h₃, pay q h₁, pay q h₂, ← shift_inf, ← q.both h₁ h₂]
  congr 2
  ext
  exact max_add_add_right .. |>.symm

end Wage

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
