module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PacketSelection
import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import Mathlib.Analysis.Complex.IsIntegral

/-! PacketField basics. For the routine finite-extension step, cf.
MixedTate.MT.KStage Little, etc.; using Arith.Place.Infinity as in FieldComparison.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PacketField
open Arith NumberField IntermediateField

variable {I : Type} {L : Leaf I}

lemma exists_sel (d : PacketField L) (i) (σ) (h : σ ∈ d.packet i) :
    ∃ p : Pick L i, d.sel p = σ := by
  obtain ⟨τ, ht⟩ := Leaf.realization d.K σ
  subst σ
  exact ⟨⟨τ, h⟩, rfl⟩

lemma select (d : PacketField L) (seat : I → d.K →+* ℂ) (h : ∀ i, seat i ∈ d.packet i) :
    ∃ p : ∀ i, Pick L i, ∀ i, d.sel (p i) = seat i :=
  Classical.axiomOfChoice (fun i => d.exists_sel i _ (h i))

def Covers (d : PacketField L) (s : Finset qbar) : Prop := (s : Set qbar) ⊆ Set.range d.φ

lemma Covers.mono {d : PacketField L} {s t : Finset qbar} (h : d.Covers s)
    (ht : t ⊆ s) : d.Covers t := ((Finset.coe_subset.mpr ht).trans h)

lemma exists_covers (L : Leaf I) (s : Finset qbar) :
    ∃ d : PacketField L, d.Covers s := by
  let r : ℂ := ↑(Real.sqrt 2)
  let S : Set ℂ := insert Complex.I (insert r ((↑) '' (s : Set qbar)))
  have hS : S.Finite := ((s.finite_toSet.image _).insert _).insert _
  have := hS.fintype
  have : FiniteDimensional ℚ (adjoin ℚ S) := by
    apply finiteDimensional_adjoin
    rintro x (rfl|rfl|⟨x,-,rfl⟩)
    · exact Complex.isIntegral_I ℚ
    · apply IsIntegral.of_pow (n := 2) (by decide)
      have h : r ^ 2 = 2 := by
        dsimp [r]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
      rw [h]
      rw [show (2:ℂ) = 1+1 by norm_num]; exact isIntegral_one.add isIntegral_one
    · exact x.property
  let K := L.D ⊔ adjoin ℚ S
  have step : adjoin ℚ S ≤ K := le_sup_right
  have h (x) (hx : x ∈ S) : x ∈ K := step (subset_adjoin _ _ hx)
  have ii := h _ (.inl rfl)
  have : NumberField K := {}
  let i : RootI K := ⟨⟨_,ii⟩, Subtype.ext Complex.I_sq⟩
  have : IsTotallyComplex K := ⟨i.isComplex⟩
  refine ⟨⟨K, le_sup_left, ii, h r (.inr (.inl rfl))⟩, fun x hx => ?_⟩
  exact ⟨⟨_,h x (.inr (.inr ⟨x,hx,rfl⟩))⟩, rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PacketField
