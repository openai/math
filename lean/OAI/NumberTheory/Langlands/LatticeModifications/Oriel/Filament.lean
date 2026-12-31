module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Word
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal

/-! # Single-word tests (including positive/plain) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}

abbrev Filament (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :=
  PIT.Upper.Word (bare x U F m).edict

theorem filament {U F m} {b s d}
    (age : x.Age U b s d F m) (x₀ : F → ℚ) :
    ∃ p : Filament x U F m,
      (bare x U F m).test.label p.pkt = x₀ ∧
      (bare x U F m).test.rank p.pkt = 1 ∧
      (0 ≤ x₀ → ∀ᶠ i in U.f, (p.text i).Plain) := by
  have sx := F.supports_extend x₀
  have ws := age.decks.wellStocked
  have r := age.scenery.rolesTest
  have : ∃ X, Usage U m.kit F x.scenery.rolesTest X ∧
      ∀ᶠ i in U.f, (X i).width = F.extend x₀ ∧ (0 ≤ x₀ → (X i).Plain) := by
    by_cases h : 0 ≤ x₀
    · obtain ⟨_,k⟩ := ws.has_heading
      obtain ⟨X,_,u,z⟩ := k.leading.plainRefill r.has Buffered.empty
        (.of_forall fun _ => Finset.empty_subset _) 0 (Wallet.const k.leading.1 sx)
        (.of_forall fun _ => Face.extend_nonneg h)
      exact ⟨X,u,z.mono fun _ a => ⟨a.2.2.2.1,fun _ => a.2.2.1⟩⟩
    · obtain ⟨_,k⟩ := ws.has_opening
      obtain ⟨X,u,z⟩ := k.signedAmmo r Buffered.empty sx
      exact ⟨X,u,z.mono fun _ a => ⟨a.2.2.1,fun b => (h b).elim⟩⟩
  obtain ⟨X,u,z⟩ := this
  let p : Filament x U F m := {
    text := X
    tag := ⟨F.extend x₀,fun _ => F.extend x₀,0⟩
    ok := {
      approaches := .const sx
      width := z.mono fun _ a => a.1
      usage := u } }
  exact ⟨p,F.pack_extend _,p.rank_eq,fun h => z.mono fun _ a => a.2 h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
