module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Smoke
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Narrow

/-!
# A desk with appointments issued out of a smoke bureau
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Clearance Iris Sweep Stitch Emission Supply Latitude Cache PIT Stereo
open Filter _root_.Topology

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {U : UFrame I} {A : Theme I}
  {c : Crew K A} {m : A.Records}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t} {b : Bid} {D : Domain S.clock}
  {V : Set (Offset S.n F)}

namespace Thermo
variable [Probe.PricingAPI]

abbrev desk (o : Thermo t) (c : Crew K A) (U : UFrame I) (m : A.Records)
    (g : Bids (Worth.Mask S) c U m) (D : Domain S.clock) (b : Bid)
    (V : Set (Offset S.n F)) : Desk (Worth.Mask S) c.years U m where
  day τ ξ := τ.Sold S V ∧
    τ.Wants S o.card b (τ.label + b.threshold o.card * τ.a) ξ
  slope := b.threshold o.card
  grant := g
  badge := { meter := o.card.meter D, bulletin := o.card.bulletin D }

omit [Serre.Available] [Probe.PricingAPI] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Worth.self_pos {ω : Worth.Mask S} :
    0 < Worth.mass ω ω ↔ 0 < (Offset.Haar S.n F S.b).real ω := by
  rw [Worth.mass, inf_idem]

lemma desk_dining (o : Thermo t) {g : Bids (Worth.Mask S) c U m}
    (good : b.Good) (hv : V ∈ 𝓝 1) :
    (o.desk c U m g D b V).Dining := by
  intro q ε he
  obtain ⟨δ,d,f⟩ := (show ∃ δ ∈ Set.Ioc (0:ℝ) 1, b.erosion S.clock.totalDim δ < ε from
    (Filter.Eventually.and (Filter.eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))
      ((good.eventually_erosion_lt S.clock.totalDim he).filter_mono nhdsWithin_le_nhds)).exists)
  obtain ⟨W,hw,r⟩ := narrow_neighborhood S d.1 1
  refine ⟨_, Filter.inter_mem hv hw, ?_⟩
  intro Ω Ωin Ωpos
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℚ)] with a ha
  have p : Task.Priced S ⟨a,q,Ω⟩ := ⟨ha, Worth.self_pos.mpr Ωpos⟩
  exact ⟨_, f.le, ⟨p, fun _ hx => (Ωin hx).1⟩, p, le_rfl,
    δ, d, fun g hg k hk => r g (Ωin hg).2 k (Ωin hk).2, rfl⟩

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
