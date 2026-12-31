module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Receipt

/-!
# Comparing receipts over different ranges of sectors
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance.Offer

open Topology.Langlands
open Plaques

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ] {u : A.Offer σ} {v : B.Offer τ}
    {b : A.ChartBook σ} {b' : B.ChartBook τ} {μ : b.Stamp} {ν : b'.Stamp}

lemma Receipt.pair {f g} (h : u.Receipt μ f) (hu : u.Valid b) (hm : b.Trusted μ)
    (k : v.Receipt ν g) (hv : v.Valid b') (hn : b'.Trusted ν)
    {V} (co : IsCO V) {c} (hc : u.CanTest V c)
    {V'} (co' : IsCO V') {c'} (hc' : v.CanTest V' c') (e : R.Haar.real V = R.Haar.real V')
    (t : ℤ) {z w : ℂ}
    (m : ∀ δ, z * (u.test δ c).price μ = w * (v.test (δ+t) c').price ν) :
    z * f (A.D.plaques.chip hc.2.small) = w * g (B.D.plaques.chip hc'.2.small) := by
  let s := u.sectors ∪ v.sectors.image (· - t)
  have hv' : v.sectors ⊆ s.image (· + t) := fun δ i =>
    Finset.mem_image.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ i),
      sub_add_cancel δ t⟩
  rw [h.read hu hm co hc (s := s) Finset.subset_union_left, e,
    k.read hv hn co' hc' hv', Finset.sum_image (add_left_injective t).injOn,
    mul_left_comm z, mul_left_comm w,
    Finset.mul_sum (a := z), Finset.mul_sum (a := w)]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun δ _ => m δ)

end Ordnance.Offer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
