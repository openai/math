module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Account
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Price

/-! # Changing tags on a crate -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Mirror

variable {I : Type} {U : UFrame I} {g : I → Gear} {S : Type*} {S' : Type*}
  {B : ∀ i, (g i).N}

namespace Epic.Crate

variable (p : Crate U g S B) (site : ∀ i, (p.stall i).Pose → S')

def retag : Crate U g S' B := ⟨fun i => { p.stall i with tag := site i }⟩

variable {p}

lemma Healthy.retag (h : p.Healthy) : (p.retag site).Healthy where
  ci := h.ci
  ordered := h.ordered
  mass := h.mass
  bound := h.bound
  solvent := h.solvent

variable {site} {a : S → ℝ} {b : S' → ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma pays_retag (e : ∀ᶠ i in U.f, ∀ x, b (site i x) = a ((p.stall i).tag x)) (E) :
    (p.retag site).Pays b E ↔ p.Pays a E := by
  refine forall_congr' fun n => forall_congr' fun ε => forall_congr' fun _ => ?_
  apply eventually_congr
  filter_upwards [e] with i hi
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  simp [Stall.bill, Stall.slice, retag, hi]

lemma full_retag (e : ∀ᶠ i in U.f, ∀ x, b (site i x) = a ((p.stall i).tag x)) (E) :
    (p.retag site).Full b E ↔ p.Full a E :=
  ⟨fun h => ⟨(pays_retag e _).mp h.pays, fun _ h' => h.spans _ ((pays_retag e _).mpr h')⟩,
   fun h => ⟨(pays_retag e _).mpr h.pays, fun _ h' => h.spans _ ((pays_retag e _).mp h')⟩⟩

lemma value_retag (e : ∀ᶠ i in U.f, ∀ x, b (site i x) = a ((p.stall i).tag x)) :
    (p.retag site).value b = p.value a := by
  have : (p.retag site).Price b = p.Price a := by
    funext t
    simp_rw [Price, full_retag e]
    rfl
  unfold value
  rw [this]

variable (site)

lemma Special.retag {K r} (h : p.Special K r) :
    (p.retag site).Special K r where
  healthy := h.healthy.retag site
  ker_pays := by
    rintro b ⟨-,t,d,f⟩
    refine Pays.anti ?_ (show b ≤ (fun _ => t) from f)
    exact h.ker_pays (a := fun _ => t) ⟨fun _ => d.1, t, d, fun _ => le_rfl⟩
  slice_full := by
    intro t d
    rw [full_retag (a := fun _ => t) (by exact Eventually.of_forall fun _ _ => rfl)]
    exact h.slice_full d
  value := by
    intro t d
    exact (value_retag (a := fun _ => t) (Eventually.of_forall fun _ _ => rfl)).trans (h.value d)

end Epic.Crate

namespace Custodian.Register

variable (p : Register U g S B) (site : ∀ i, (p.acct i).stall.Pose → S')

def retag : Register U g S' B :=
  ⟨fun i => { p.acct i with stall := { (p.acct i).stall with tag := site i } }⟩

variable {p}

lemma Fiscal.retag {r} (h : p.Fiscal r) : (p.retag site).Fiscal r :=
  ⟨h.epi, Epic.Crate.Special.retag (p := p.crate) site h.special⟩

end Custodian.Register
end OAI.NumberTheory.Langlands.LatticeModifications
