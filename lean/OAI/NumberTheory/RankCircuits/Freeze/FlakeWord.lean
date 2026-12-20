module

public import OAI.NumberTheory.RankCircuits.Freeze.Dock
public import OAI.NumberTheory.RankCircuits.Crystal.Flake

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Crystal.Deck Harp Square Crystal.Port

set_option synthInstance.maxSize 4096

variable {E : Env} {z : Archive}

section bead
variable (s t : Rod E) (h c : ℕˢ) (w : Hy Z) (m j : ℤˢ)

@[internal] def beadWord (i : Iris E) : Line E :=
  opack fun p => facet i h c w m j (ipair (s p) (t p))

@[internal] def bead : Roving E :=
  opack fun i => play (beadWord s t h c w m j i)

/-- QC-reading with uniform parameters. -/
theorem bead_ready {C : Obj} (color : ToneSpace E ⟶ᵢ C)
    {d e : ℝˢ} {p : HPrime} (q : p.num ≤ brim) (hy : IsLabel E w)
    (hh : h ∣ masterN E) (hc : c ∣ masterN E)
    (hm : m = 1 ∨ m = 0)
    (hd : 3*(h : ℝˢ)^2 + allowance ≤ d)
    (he : 2*p.num*(j : ℝˢ)^2*(h : ℝˢ)^2 + (c : ℝˢ)^2 + allowance ≤ e)
    (d₁ : d ≤ roof E) (d₂ : e ≤ roof E) :
    Crystal.Port.Ready color s t p (384*sealDepth) d e (bead s t h c w m j) := by
  rintro i rfl
  exact ⟨beadWord s t h c w m j i, by standardize; rfl, fun _ =>
    ⟨_,gate i h c w m j q hy hh hc hm hd he d₁ d₂,
      fun x _ => by standardize; rfl⟩⟩
end bead

variable (r s : Row) (Γ : Gamma E) (h c : ℕˢ) (y : Strings E) (m j : ℤˢ)

@[internal] def beads (i : Iris E) : Pixel E ⟶ᵢ Line E :=
  opack fun k => beadWord (oneRow E r (Γ k)) (oneRow E s (Γ k)) h c (y k) m j i

@[internal] def beadsWord (i : Iris E) : Line E :=
  ★[b := beads r s Γ h c y m j i](∏ k, b k)

@[internal] def string : Roving E :=
  opack fun i => play (beadsWord r s Γ h c y m j i)

theorem string_apply (i : Iris E) :
    string r s Γ h c y m j i = play (beadsWord r s Γ h c y m j i) := by standardize; rfl

theorem string_closed (P : Roving E → Prop) (one : P 1)
    (mul : ∀ {A B}, P A → P B → P (A*B))
    (ea : ∀ k, P (bead (oneRow E r (Γ k)) (oneRow E s (Γ k)) h c (y k) m j)) :
    P (string r s Γ h c y m j) := by
  let b : Irises E ⟶ᵢ Pixel E ⟶ᵢ Line E := opack (beads r s Γ h c y m j)
  let row (S : Finset (Dot E)) : Roving E :=
    ★(fun i => Rack.play (∏ k ∈ S, b i k))
  suffices ∀ S, P (row S) by
    have eq : string r s Γ h c y m j = row Finset.univ := by
      dsimp only [row,b]; standardize; rfl
    rw [eq]
    exact this _
  intro S; induction S using Finset.induction_on with
  | empty =>
    rw [show row ∅ = 1 by
      standardize
      funext i
      rw [Finset.prod_empty]
      exact @Rack.play_one _ _ _ (Classical.typeDecidableEq _)]
    exact one
  | insert k S hk ih =>
    convert mul (ea (std k)) ih using 1
    standardize
    funext i
    rw [Finset.prod_insert hk]
    exact @Rack.play_mul _ _ _ (Fintype.ofFinite _) _ _

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
