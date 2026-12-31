module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Pegged

/-!
# Exchange rates and units between two reheated economies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open Supply Vacuum Filter Finset
open scoped Topology

variable {I : Type} {U : UFrame I} {r q : I → RateCard}

/-- Exchange: `q` is year-of-excursion economy, `r` the book to be
warmed up. `p` is the premium per slot of `r` over `q`.
`B` is a slightly relaxed budget on *all* exchanged words. -/
structure Exchange (U : UFrame I) (T : Tray) (q r : I → RateCard)
    (p : ℕ → ℝ) (B : ℝ) : Prop where
  prices : T.Prices U q
  pos : ∀ j ∈ T.badges.slots, 0 < p j
  tends : ∀ x ∈ T.badges, Tendsto (fun i => (r i).rate x / (q i).rate x) U.f (𝓝 (p x.slot))
  cover : ∀ Z, Z ⊆ T.badges.slots → ∏ j ∈ Z, p j ∈ Set.Ioo B⁻¹ B

namespace Exchange

variable {T : Tray} {p : ℕ → ℝ} {B : ℝ} (h : Exchange U T q r p B)

include h

lemma one : 1 < B := by
  simpa using (h.cover ∅ (empty_subset _)).2

lemma cash : 0 < B := zero_lt_one.trans h.one

lemma paid : T.Prices U r := by
  intro x hx y hy e g
  have t := (h.prices x hx y hy e g).mul
    ((h.tends _ hx).div (h.tends _ hy) (h.pos _ (mem_image_of_mem _ hy)).ne')
  rw [zero_mul] at t
  apply t.congr
  intro i
  simp only [Pi.div_apply]
  rw [mul_comm, div_div_div_comm, div_mul_cancel₀]
  exact div_ne_zero ((q _).pos _).ne' ((q _).pos _).ne'

variable {A D : Badges} (a : A ⊆ T.badges)
include a

lemma slot {j} (hj : j ∈ A.slots) :
    Tendsto (fun i => (r i).slot A j / (q i).slot A j) U.f (𝓝 (p j)) := by
  obtain ⟨x,hx,f⟩ := mem_image.mp hj
  obtain ⟨b,hb,k⟩ := exists_max_image (A.atSlot j) T.lagsKey ⟨x,Badges.mem_atSlot.mpr ⟨hx,f⟩⟩
  obtain ⟨u,e⟩ := Badges.mem_atSlot.mp hb
  have g (y) (v : y ∈ A) (s : y.slot = j) (n : y ≠ b) : T.lags y b :=
    (Tray.lags_total (a v) (a u) n).resolve_right fun l =>
      (Tray.lags_iff.mp l).not_ge (k y (Badges.mem_atSlot.mpr ⟨v,s⟩))
  have w := h.tends b (a u)
  rw [e] at w
  apply w.congr'
  filter_upwards [h.prices.sorted,h.paid.sorted] with i m n
  rw [m.top a u e g,n.top a u e g]

lemma total : ∏ j ∈ A.slots, p j ∈ Set.Ioo B⁻¹ B :=
  h.cover _ (image_subset_image a)

lemma total_pos : 0 < ∏ j ∈ A.slots, p j :=
  (inv_pos.mpr h.cash).trans (h.total a).1

lemma unit :
    Tendsto (fun i => (r i).unit A / (q i).unit A) U.f (𝓝 (∏ j ∈ A.slots, p j)) := by
  simp only [RateCard.unit, ← prod_div_distrib]
  exact tendsto_finsetProd _ fun _ j => h.slot a j

lemma par {j} (e : A.slots = {j}) :
    p j ∈ Set.Ioo B⁻¹ B ∧ Tendsto (fun i => (r i).unit A / (q i).unit A) U.f (𝓝 (p j)) := by
  simpa [e] using And.intro (h.total a) (h.unit a)

lemma spread (d : D ⊆ T.badges) (e : A.slots = D.slots) :
    Tendsto (fun i => ((r i).unit A / (r i).unit D) / ((q i).unit A / (q i).unit D))
      U.f (𝓝 1) := by
  have t := (h.unit a).div (h.unit d) (h.total_pos d).ne'
  rw [e, div_self (h.total_pos d).ne'] at t
  convert t using 2
  exact div_div_div_comm ..

lemma costs : ∀ᶠ i in U.f, (q i).unit A ≤ B*(r i).unit A ∧ (r i).unit A ≤ B*(q i).unit A := by
  refine ((h.unit a).eventually (isOpen_Ioo.mem_nhds (h.total a))).mono fun i hi => ?_
  have u := (q i).unit_pos A
  refine ⟨?_,(div_le_iff₀ u).mp hi.2.le⟩
  have := (div_lt_div_iff₀ h.cash u).mp (show 1/B < _ from ((one_div B).trans_lt hi.1))
  rw [one_mul,mul_comm] at this
  exact this.le

end Exchange
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
