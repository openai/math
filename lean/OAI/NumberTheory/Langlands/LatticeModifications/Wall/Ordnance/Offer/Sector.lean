module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leaf.Price
public import OAI.NumberTheory.Langlands.Plaques.PlaqueWeightBound

/-!
# Adding the quoted prices
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance.Offer
open Plaques Finset Lab

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {b : A.ChartBook σ} (w : A.Offer σ) (μ : b.Stamp)

def pay (c : Set A.D.D) : ℂ :=
  ∑ δ ∈ w.sectors, (w.leaf δ c).price μ

variable {μ w}

namespace Valid
variable (h : w.Valid b) (hμ : b.Trusted μ)
include h hμ

lemma sectorAdd (δ) :
    A.D.plaques.CoinAdd w.U w.O (fun c => (w.leaf δ c).price μ) := by
  intro a z ha hz hu d
  dsimp only
  rw [(h.union δ d ha hz hu).price hμ, one_mul]

lemma zero {δ} (hn : δ ∉ w.sectors) {c}
    (hc : A.D.plaques.Coin w.U w.O c) :
    (w.leaf δ c).price μ = 0 := by
  rw [h.blank hn hc]
  exact (h.sectorAdd hμ δ).empty

lemma sum_eq {c} (hc : A.D.plaques.Coin w.U w.O c) {s} (hs : w.sectors ⊆ s) :
    w.pay μ c = ∑ δ ∈ s, (w.leaf δ c).price μ :=
  sum_subset hs fun _ _ out => h.zero hμ out hc

lemma add :
    A.D.plaques.CoinAdd w.U w.O (w.pay μ) := by
  intro a z ha hz hu d
  unfold pay
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => h.sectorAdd hμ _ ha hz hu d


lemma window {V c} (testOK : w.CanTest V c)
    {s} (hs : w.sectors ⊆ s) :
    w.pay μ (flood w.U c) = ∑ δ ∈ s, (w.test δ c).price μ :=
  h.sum_eq hμ (testOK.2.pay h.patrol h.co testOK.1) hs

omit hμ in
lemma bound {T y m} (aff : μ.Affords T y m) {t r}
    (cheap : w.q.dir.Cheap w.script t r (w.q.dir.old.vec y)) {c}
    (hc : A.D.plaques.Coin w.U w.O c) :
    ‖w.pay μ c‖ ≤ w.sectors.card * (T.bill t r * m) := by
  unfold pay
  simpa using norm_sum_le_of_le w.sectors fun δ _ =>
    (h.reach δ hc).price_bound aff cheap

lemma bounded :
    ∃ C, ∀ c, A.D.plaques.Coin w.U w.O c → ‖w.pay μ c‖ ≤ C := by
  obtain ⟨T,y,m,hy,a⟩ := hμ.affords
  obtain ⟨t,r,cheap⟩ := w.eligible.reach w.healthy.valid hy
  exact ⟨_, fun _ => h.bound a cheap⟩

end Valid
end Ordnance.Offer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
