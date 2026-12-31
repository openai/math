module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting.Ferrule
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Joint reading from a factory
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT _root_.Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
variable {p : x.Buttons} {s : ℕ → ℕ} {c : Seal.Mode} {F : Face} {m : S.Records}

namespace Painting

open Lab Probe

variable {D ι : Type} (P : x.Painting U F m D ι)

variable [AddCommGroup D] {σ : Type} {q : σ → Forge (x.machine m)}
  {θ : σ → ℚ →+ Entry I D}

omit [Serre.Available] in
private theorem migrate {z : Forge.Wheel q}
    (i : z.Ok (P.redress a).edict θ)
    (r : ∀ j, (a j).rolesTest ⊆ (b j).rolesTest) :
    z.Ok (P.redress b).edict θ := by
  refine ⟨fun j => ?_,i.disj⟩
  have k := i.deploy j
  refine ⟨⟨k.usage.enlarge (.of_forall fun _ => le_rfl) (fun _ => id)
    (.of_forall r), k.grows, k.loaded⟩,k.axis,k.license⟩

omit [Serre.Available] in
theorem sharedWheel [Finite σ] (h : x.Enlarges U a b p s F m)
    (f : Forge.Factory q (P.redress a).edict θ) :
    ∃ z : Forge.Wheel q, z.Ok (P.redress a).edict θ ∧ z.Ok (P.redress b).edict θ := by
  obtain ⟨_,ha⟩ := h.src
  let c : x.Layouts := fun i => { a i with rolesTest := (a i).rolesTest ∩ (b i).rolesTest }
  have fc : Forge.Factory q (P.redress c).edict θ :=
    ⟨f.stocks, fun i => ⟨(f.backs i).axis,(f.backs i).honors⟩⟩
  have plan := LoomPlan.hireFrom_sound (s := m.station U F) ha.decks.growing
    (ha.decks.heading.2.mono fun _ h => h.has) h.common .zero
  let : Encodable σ := Encodable.ofCountable _
  obtain ⟨_,k⟩ := fc.make plan Encodable.encode_injective
  exact ⟨_,migrate P k (fun _ => Set.inter_subset_left),
    migrate P k (fun _ => Set.inter_subset_right)⟩

theorem sharedLink [Finite σ] [Forge.DialLaw]
    (h : x.Enlarges U a b p s F m)
    (f : Forge.Factory q (P.redress a).edict θ)
    {k k'} (i : (P.redress a).bill.Stocked k) (j : (P.redress b).bill.Stocked k')
    {L : Lab ι} (c : (P.edict.stencil 0 θ).Covers L)
    (e : (P.edict.stencil 0 θ).route.Enters (orthant σ) P.head.cone) :
    Nonempty (TillLink (P.redress a).bill (P.redress b).bill
      ((h.toGrowth.includes F m).seeds P.head.eff) L (.id _) 1) := by
  let : Fintype σ := Fintype.ofFinite _
  obtain ⟨_,u,v⟩ := P.sharedWheel h f
  exact P.ferrule h.toGrowth (Forge.DialLaw.calibrated u i.basic)
    (Forge.DialLaw.calibrated v j.basic) i j.toSetup c e

end Painting
end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
