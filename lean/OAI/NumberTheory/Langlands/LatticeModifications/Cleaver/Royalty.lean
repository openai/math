module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.CacheOracle
public import OAI.NumberTheory.Langlands.CatExact
import OAI.NumberTheory.Langlands.RevenueAcross

/-! # Royalty agreement across the ray -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Cache PIT Cuisine Cuisine.Quest LongBridge _root_.CategoryTheory
open scoped Ac

variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I} {U : UFrame I} {p q : Lamps M} {c : Curtain p q}
  (g : Glass U c)
variable {Z : Type} [GeneralizedBooleanAlgebra Z]


/-- The row at this joint year assembles the positive claims
measured by K along g. -/
structure Royalty (Ω : Z) (b : Batch M.N) (v : Vault p)
    (K : Z → Sb (meal U q b)) {Y : (till U p).C}
    (β : Z → Mor (v.cash U b) Y) : Prop where
  ray : Ray g v b
  assembly : ∃ μ, Assembly Ω (fun m => g.α.atSub ray.iso (K m)) μ β

variable {g} {Ω : Z} {b : Batch M.N} {v : Vault p}
  {K : Z → Sb (meal U q b)} {X : (bowl U q).C} {Y : (till U p).C}
  {f : Z → Mor (meal U q b) X} {β : Z → Mor (v.cash U b) Y}
theorem Royalty.assembled (h : Royalty g Ω b v K β) :
    (Row.mk _ _ β).Assembled Ω :=
  ⟨_, h.assembly⟩

theorem Royalty.agreement [LengthComplete (bowl U q).C] [LengthComplete (till U p).C]
    (h : Royalty g Ω b v K β)
    (a : ∃ μ, Assembly Ω K μ f) :
    ∃ i : (Row.mk _ _ f).map g.α.cat ≅ Row.mk _ _ β, i.hom.src = h.ray.iso.hom := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := h.assembly
  obtain ⟨i,sq⟩ := a.iso_across b g.scales h.ray.iso (fun _ => rfl)
  exact ⟨Row.isoMk h.ray.iso.cat i.cat
    (fun m => (g.α.atMor_eq_iff ..).mp (sq m)), rfl⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
