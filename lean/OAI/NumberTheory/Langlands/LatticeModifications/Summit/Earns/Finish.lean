module

public import OAI.NumberTheory.Langlands.LatticeModifications.ParlorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Alloy
public import OAI.NumberTheory.Langlands.LatticeModifications.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Deals
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Fare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Trace

/-!
# Parlor pays from the earning API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

variable [Vent] [HaveLocale] {σ}

theorem Earns.deals (h : σ.Earns) : σ.Deals σ.Selected := by
  choose ν avg paid using fun a =>
    l.exists_paid_average Ω σ.hΩ a (fun _ => ⟨σ.ν₀,h.sound.average⟩)
  refine DealBook.deals {
    sound := h.sound
    avg := ν
    average := avg
    weight := fun a r => ((paid a).weight r).symm
    trades := fun a i _ => h.surplus (avg a).toBalanced i
    select := ?_ }
  intro U hm
  obtain ⟨τ,av,lim⟩ := Setting.exists_average_ultralimit
    (u := U.ultra) (s := fun a => ν a.2) (Eventually.of_forall fun _ => avg _)
  refine ⟨τ, ⟨τ, ⟨av,?_⟩, rfl⟩,
    h.reckoning av.toBalanced (Eventually.of_forall fun _ => (avg _).toBalanced) lim⟩
  intro b s hs
  exact tendsto_nhds_unique (Setting.amount_tendsto_of_pointwise lim _)
    (tendsto_const_nhds.congr' (hm.mono fun _ ha =>
      ((paid _).leg ha b _ (σ.view b).continuous (σ.leg b) s hs).symm))

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
