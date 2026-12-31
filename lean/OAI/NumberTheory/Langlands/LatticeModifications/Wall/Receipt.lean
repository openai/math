module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer.Sector
public import OAI.NumberTheory.Langlands.Plaques.WeightExtension
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster

/-!
# Receipts

Pricing an offer gives a continuous functional on label weights. This
file handles existence and testing criteria. Uniqueness can use the fact
we will be able to compare at *arbitrarily fine* independent plaques.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands

open Set Plaques MeasureTheory

namespace Ordnance.Offer

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {b : A.ChartBook σ}

def Receipt (w : A.Offer σ) (μ : b.Stamp) (f : A.D.plaques.weights →L[ℂ] ℂ) : Prop :=
  ∀ ⦃V⦄, IsCO V → ∀ ⦃c⦄ (hc : w.CanTest V c),
    f (A.D.plaques.chip hc.2.small) = R.Haar.real V * w.pay μ (flood w.U c)

variable {w : A.Offer σ} {μ : b.Stamp} {f : A.D.plaques.weights →L[ℂ] ℂ}

lemma Receipt.read (p : w.Receipt μ f) (v : w.Valid b) (t : b.Trusted μ)
    {V} (co : IsCO V) {c} (hc : w.CanTest V c) {s} (hs : w.sectors ⊆ s) :
    f (A.D.plaques.chip hc.2.small) =
      R.Haar.real V * ∑ δ ∈ s, (w.test δ c).price μ := by
  rw [p co hc, v.window t hc hs]


variable [R.Valid]

lemma Valid.receipt_bound (v : w.Valid b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ ⦃μ⦄, b.Trusted μ → ∀ C,
        (∀ c, A.D.plaques.Coin w.U w.O c → ‖w.pay μ c‖ ≤ C) →
        ∃ f, w.Receipt μ f ∧ ‖f‖ ≤ K*C := by
  obtain ⟨K,hK,h⟩ := coin_extension R.Haar v.co v.patrol v.coloring
  refine ⟨K,hK,?_⟩
  intro μ t C bound
  obtain ⟨f,bd,-,e⟩ := h _ (v.add t) C bound
  exact ⟨f,fun _ co _ hc => e _ co hc.1 _ hc.2,bd⟩

lemma Valid.receipt (v : w.Valid b) (t : b.Trusted μ) :
    ∃ f, w.Receipt μ f := by
  obtain ⟨_,-,h⟩ := v.receipt_bound
  obtain ⟨C,hC⟩ := v.bounded t
  obtain ⟨f,hf,-⟩ := h t C hC
  exact ⟨f,hf⟩

end Ordnance.Offer

namespace AfterFine
variable {R : Roster} {D : Setting R}
    {P : Subgroup R.JAll → Set D.D → Prop}

lemma test (e : AfterFine D P)
    (q : D.plaques.weights → Prop)
    (hc : IsClosed {x | q x}) (h0 : q 0)
    (ha : ∀ x y, q x → q y → q (x+y)) (hm : ∀ (z : ℂ) x, q x → q (z • x))
    (h : ∀ ⦃V⦄, IsCO V → ∀ ⦃c⦄, P V c →
      ∀ (hs : c ∈ D.plaques.small), q (D.plaques.chip hs))
    (x) : q x := by
  refine D.plaques.coin_test q hc h0 ha hm (fun s hs => ?_) x
  obtain ⟨V,O,hV,co,col,p⟩ := e.select hs
  exact ⟨V,O,hV,col,fun c hc => h co (p c hc) hc.small⟩

lemma ext (e : AfterFine D P) {f g : D.plaques.weights →L[ℂ] ℂ}
    (h : ∀ ⦃V⦄, IsCO V → ∀ ⦃c⦄, P V c →
      ∀ (hs : c ∈ D.plaques.small), f (D.plaques.chip hs) = g (D.plaques.chip hs)) :
    f = g := by
  exact ContinuousLinearMap.ext (e.test (fun x => f x = g x)
    (isClosed_eq f.continuous g.continuous) (by simp)
    (by intros x y hx hy; simp only [map_add,hx,hy])
    (by intros z x hx; simp only [map_smul,hx]) h)

end AfterFine
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
