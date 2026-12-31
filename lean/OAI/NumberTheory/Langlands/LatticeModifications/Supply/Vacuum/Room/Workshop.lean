module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Ream
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Skim

/-!
# Product room
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


variable {N : Ac.{0}} [Tensor N]
variable {T : Tray} {F : Face} {r : RateCard} {c : Cost N} {b : Book N Token}
    {A B C : Tokens} {m : Marker} {R : ℝ}

/-- Enough room for all boxes of radius R. -/
structure Room (T : Tray) (F : Face) (r : RateCard) (b : Book N Token) (c : Cost N)
    (R : ℝ) where
  L : ℝ
  σ : ℕ → (Col → ℝ) → ℝ
  p : Budget
  names : T.Names
  bound : R + (T.kit.tokens.slack : ℝ) ≤ L
  sonde : Sonde T F L b c r σ p

namespace Room

variable (h : Room T F r b c R)

def price (A : Tokens) (s) := h.σ s (restrict A.widthR s)

def volume (A : Tokens) := ∏ s ∈ F.slots, h.price A s

def err := h.p.gap F.slots.card

lemma nonneg : 0 ≤ h.err := h.p.gap_nonneg _

lemma sized (a : TestWord F T.kit R A m) {s} (g : s ∈ F.slots) :
    Sized h.p (c.rank (b.v (crop {s} A)) / r.rate (m.token s).pay) (h.price A s) := by
  obtain ⟨X,p⟩ := a.toBox.split
  have k := h.sonde.size ((a.principal p).balloon p.plain h.names h.bound g)
    (a.stow (blank_principal p) sdiff_subset sdiff_disjoint.symm g)
  rw [← crop_union, union_sdiff_of_subset p.subset,crop_width] at k

  have e : X.widthR = A.widthR := by ext; unfold Tokens.widthR; rw [p.width]
  rw [e] at k; exact k

lemma cap (a : TestWord F T.kit R A m) {s} (g : s ∈ F.slots) :
    c.rank (b.v (crop {s} A)) ≤ h.p.M * r.rate (m.token s).pay :=
  (div_le_iff₀ (r.pos _)).mp (le_of_abs_le (h.sized a g).left)

lemma rank (a : TestWord F T.kit R A m) :
    |c.rank (b.v A)/r.scale.unit m - h.volume A| ≤ h.err := by
  have k := h.sonde.studio.rank_prod a.valid F.slots
  rw [a.crop_eq] at k
  rw [k,a.scale,←prod_div_distrib]
  exact h.p.prod_close (fun _ g => (h.sized a g).left)
    (fun _ g => (h.sized a g).right) (fun _ g => (h.sized a g).close)

lemma change_rank (a : TestWord F T.kit R A m) (u : TestWord F T.kit R C m)
    (e : C.width = A.width) :
    c.rank (b.v C) - c.rank (b.v A) ≤ 2*h.err*r.scale.unit m := by
  rw [←div_le_iff₀ (r.scale.unit_pos _),sub_div]
  have k : h.volume C = h.volume A := by
    have : C.widthR = A.widthR := by ext; unfold Tokens.widthR; rw [e]
    simp only [volume,price,this]
  linarith only [(abs_le.mp (h.rank u)).2,(abs_le.mp (h.rank a)).1,k]

lemma high (a : TestWord F T.kit R A m) (u : TestWord F T.kit R C m)
    (j : CatWords A B C) (k : Blank B ∨ C.Plain) :
    High c (b.mul A B C) (h.err * r.scale.unit m) := by
  suffices g : ∀ s ∈ F.slots, High c
      (b.mul (crop {s} A) (crop {s} B) (crop {s} C)) (h.p.e * r.rate (m.token s).pay) by
    have z := h.sonde.studio.high_prod h.p j u.valid (fun s => r.rate (m.token s).pay)
      (fun _ => (r.pos _).le)
      (fun _ s => h.cap a s) (fun _ s => h.cap u s) g
    rw [a.crop_eq,u.crop_eq,crop_id ((Tokens.slots_mono j.right).trans u.fits.slots),
        ← a.scale] at z
    exact z
  intro s g
  rw [←j.eq,crop_union]
  cases k with
  | inl k =>
    obtain ⟨X,p⟩ := a.toBox.split
    have z := h.sonde.blank ((a.principal p).balloon p.plain h.names h.bound g)
      (a.stow (blank_principal p) sdiff_subset sdiff_disjoint.symm g)
      (u.stow k j.right (j.disj.mono_left p.subset) g)
      (j.disj.mono ((crop_sub ..).trans sdiff_subset) (crop_sub ..))
    rw [←crop_union,union_sdiff_of_subset p.subset] at z; exact z
  | inr k =>
    refine h.sonde.plain (a.balloon (k.mono j.left) h.names h.bound g) ?_
      (j.disj.mono (crop_sub ..) (crop_sub ..))
    rw [←crop_union,j.eq]
    exact u.balloon k h.names h.bound g

end Room

lemma Room.slim {w : Weave N Badge} (h : Room T F r (T.weaveBook w) c R)
    {ε : ℝ} (z : Skim T F r c w h.L ε) :
    Slim T F r.scale c w R h.p.M ε := by
  intro A m a s g
  exact ⟨h.cap a g, by
    obtain ⟨X,p⟩ := a.toBox.split
    have k := z ((a.principal p).balloon p.plain h.names h.bound g)
      (a.stow (blank_principal p) sdiff_subset sdiff_disjoint.symm g)
    rw [←crop_union,union_sdiff_of_subset p.subset] at k; exact k⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
