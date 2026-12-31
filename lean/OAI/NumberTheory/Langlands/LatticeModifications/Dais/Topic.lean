module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Drop
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Era appointment at a horizontal seat and pair event

`Topic`: stationary appointment setting (palette, donor, rotated
event, horizontal rank actor). No campaign or entitlement assumptions
in the type. `q.Pad U`: individual Era appointment. When the setting
is viable and facet fits, there are successful ordinary rank calls
on the pair at any tempo and palette in scope.

Solver downstream handles licensing and appointments with
positive mask contact certificates (CoFi).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dais

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

/-- Geometry together with an actor asking for activation. -/
structure Topic (W : Palace S) where
  P : Stay W
  g : Rise P.l Unit
  s : Slam.Slate S
  e : Slam.Event s g
  ribbon : Slam.Drop s

namespace Topic
variable (q : Topic W) {I : Type} {U : UFrame I}

abbrev t := q.s.t q.g
abbrev p := q.P.pulp q.t
abbrev θ := q.e.play q.ribbon
abbrev Facet := q.θ.pair.face
abbrev Pad (U : UFrame I) := (q.P.seat.script.theme I).Pad U
abbrev Rank (i : q.Pad U) := q.p.RankDeck q.Facet {i.card} i.data
abbrev Apt (i : q.Pad U) := (q.p.patch I).Apt q.Facet q.p.face i

lemma nonempty : q.Facet.Nonempty :=
  ⟨_, Finset.mem_union_left _ q.θ.left.property⟩

lemma apt_iff_rank (i : q.Pad U) : q.Apt i ↔ q.Rank i :=
  Pulp.apt_iff_rankDeck (P := q.p) q.nonempty i

lemma ci {i : q.Pad U} (h : q.Rank i) : U.CI :=
  (h.under.valid.tempo i.card (Finset.mem_singleton_self _)).ci

/-- Request pair rank appointments:
any valid tempo/name/palette (between the pair and ordinary palettes). -/
lemma has_rank [VelocityKit.{0}] (viable : q.p.Viable)
    {t : Tempo U} (ht : t.Valid) (n : ℕ) {G : Face}
    (lo : q.Facet ⊆ G) (hi : G ⊆ q.P.face) :
    ∃ m, q.Rank ⟨G, t, n, m⟩ := by
  obtain ⟨m, ok⟩ := viable.has_apt ht n q.nonempty lo hi
  exact ⟨_, (q.apt_iff_rank _).mp ok⟩

end Topic

end OAI.NumberTheory.Langlands.LatticeModifications.Dais
