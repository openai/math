module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Target
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cargo
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet.Limit.Vault
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Marker.MarkProfile
import OAI.NumberTheory.Langlands.Panel.PanelNormalize
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Delivery of sight

One caller of the packet engine on a padded alphabet. The recipe:

* Choose reel and get its package;
* furnish cabinets (on unpadded alphabet) and cargo;
* use this module (independent of engine itself) to receive a result
  with always sparse panel and chambers.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Restr Restr.Packet

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω]
  {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]

theorem always_left [Panel.BookAPI] (h : SparsePadding.{0})
    (P : Panel (Ω × Book.Pad Ω) C D) : AlwaysSparse P.left :=
  ⟨P.sparse_left h, fun k hk => (P.rescale k hk).sparse_left h⟩
end

variable {Ω Ξ : Type} {K P : GField} {R : Request K P} {c rate : ℝ}

@[implicit_reducible]
def peel (D : Result (Ω × Ξ) R c rate) : Result Ω R c rate where
  panel := D.panel.left
  rate_eq := D.rate_eq
  __ := D

variable [EN.Env] {p : ℕ} [Fact p.Prime] [Finite Ω] [Nonempty Ω]
  {I : Type} {U : UFrame I}
  {L : Panel.Law (Ω × Book.Pad Ω)} (B : Package R c L)
  {v : R.V} {ρ : Gp p → K.G}

theorem deliver [Panel.BookAPI] [Win.RoomAPI] [CabinetAPI]
    (pad : SparsePadding.{0}) (a : AssemblyThm)
    (hv : R.world.addr v = none) (hr : L.rate = rate)
    [U.CI] {roots : I → Foot K P (Ω × Book.Pad Ω)}
    (good : ∀ i, (roots i).ladder.Good L)
    (node : ∀ x, 0 ≤ width x → Nonempty (Footing U roots B x))
    {Cs : I → Cabinet Ω p rate}
    (cargo : Cargo U roots (fun i => (Cs i).signals) (fun i => (Cs i).bank) v.val ρ) :
    ∃ D : Result Ω R c rate, D.Wild ∧ AlwaysSparse D.panel ∧
      ∀ x, 0 < width x → ∃ C : Cabinet Ω p rate,
        Nonempty (Chamber D.panel (D.diagram.loc v) x C.signals ρ C.bank) := by
  subst rate
  obtain ⟨d, hd⟩ := B.gather a
  refine ⟨peel (B.result hd), B.result_wild hd, always_left pad _, ?_⟩
  obtain ⟨C, ⟨l⟩⟩ := CabinetAPI.limit U Cs
  intro x hx
  obtain ⟨t⟩ := node x hx.le
  exact ⟨C, Cargo.chamber t cargo good l.rig C.bank
    (fun _ k x w _ s hb => l.key k x w hb s) hv hx (Marker.request_short R) hd⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
