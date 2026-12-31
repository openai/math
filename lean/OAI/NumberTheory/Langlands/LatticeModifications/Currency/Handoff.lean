module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Readout
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Shipment

/-!
# Push a measurement through compatible changes of calibration

For quotes (pullback), use `Pair.Waybill.quotes`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {b b' c c' : Base S} {s t : Format}
  {x : Station b s} {x' : Station b' s} {y : Station c t} {y' : Station c' t}
  {f : b.cat → b'.cat} {g : c.cat → c'.cat}
  {M : Type}

abbrev handoff (p : Waybill x x' f) (q : Waybill y y' g)
    (k : Imprint x.wire y.wire M) : Imprint x'.wire y'.wire M :=
  p.eqw ▸ q.eqw ▸ k

variable [GeneralizedBooleanAlgebra M]
  {k : Imprint x.wire y.wire M} {bank : Bank S} {Ω : M}

lemma Reading.handoff {χ : b'.cat → ℝ} {ψ : c'.cat → ℝ} {z : ℝ}
    (h : Reading x y k bank Ω (χ ∘ f) (ψ ∘ g) z)
    (p : Waybill x x' f) (q : Waybill y y' g) :
    Reading x' y' (handoff p q k) bank Ω χ ψ z := by
  cases x'; cases p.eqw
  cases y'; cases q.eqw
  refine ⟨h.closed,h.credit,h.smallX,h.smallY,h.refine,
    fun _ => p.ok q (h.ok _), h.copies, h.copies', ?_⟩
  intro π s t K L hf hs ht
  have a := h.valid hf (p.valid q _ hs) (q.valid p _ ht)
  simp only [p.bracket q] at a
  exact a

lemma ColorReading.handoff {χ : b'.cat → ℂ} {ψ : c'.cat → ℂ} {z : ℂ}
    (h : ColorReading x y k bank Ω (χ ∘ f) (ψ ∘ g) z)
    (p : Waybill x x' f) (q : Waybill y y' g) :
    ColorReading x' y' (handoff p q k) bank Ω χ ψ z := by
  obtain ⟨_,_,_,_,a,b,c,d,e⟩ := h
  exact ⟨_,_,_,_,a.handoff p q,b.handoff p q,c.handoff p q,d.handoff p q,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
