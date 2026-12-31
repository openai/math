module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Inbox
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
Ordinary solvency backs minted health.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open Filter
open scoped Ac Topology

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type} {S : Type*} {U : UFrame I} {c : Capsule C sites}
variable {t : ℕ → ∀ i, sites i → Prop} {v : ℝ}

lemma has_reserve [U.CI] (hv : c.Valid U) (hp : c.Paid U t v) (ht : Monotone t) :
    ∃ K, c.Award U t v K := by
  have hm : ∀ i, Monotone (c.inbox t i) := fun i _ _ h =>
    Set.image_mono (fun x => ht h i x)
  apply hp.upper.exists_valid (.of_forall hm) (.of_forall c.mass_pos) (.of_forall c.unit_pos)
  · obtain ⟨k,h⟩ := hv.mass_le
    refine ⟨max 1 k, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
    filter_upwards [h] with i hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (c.unit_pos _).le)
  · exact .of_forall fun _ => (rk_bot).ge

lemma peak_reserve (hp : c.Paid U t v) (s : Store sites S)
    (ht : ∀ i n, s.tier i n ⊆ {x | t n i x})
    {K} (hk : c.Award U t v K) :
    Shipment.Peak U c s K v := by
  refine ⟨hk.tendsto hp.lower (.of_forall c.unit_pos), ?_⟩
  intro n ε he
  filter_upwards [hk.hits n ε he] with i hi x hx
  exact hi _ ⟨x, ht i n hx, rfl⟩

lemma Shipment.healthy_paid [U.CI] {g : I → Mirror.Gear} {B : ∀ i, (g i).N}
    (m : Shipment g B c) (s : Store sites S)
    (hv : c.Valid U) (hp : c.Paid U t v) (ht : Monotone t)
    (le : ∀ i n, s.tier i n ⊆ {x | t n i x}) (hs : ∀ i, Monotone (s.tier i)) :
    (m.crate s U).Healthy := by
  obtain ⟨_,hk⟩ := has_reserve hv hp ht
  exact m.healthy s (Shipment.legit s hv hs) (peak_reserve hp s le hk)

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
