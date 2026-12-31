module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Whistle

/-! Viewing coefficient movement as a functor on hearts. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Direct

open Supply Emission ArithmeticShtukas.Provenance

set_option backward.isDefEq.lazyProjDelta false


open PIT Filter WireSys Couture
open scoped Ac

variable [Serre.Available.{0}]

section

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
variable {J : Type} {S : Script} {T : Theme J}
variable {x : Costume E S} {v : x.View}
variable {y : Costume.Yearly E T} {w : ∀ j, (y j).View}

/-- At one year: exact transfer of multipliers on chosen coordinates
and according to `Z` for all cuts on the global wires. -/
def Carry (Z : Chime x v y w) (U : UFrame J) (a : S.Record) (b : T.Records) :=
  a.Sound ∧
  (∀ᶠ j in U.f, (b j).Sound ∧ a.tray = (b j).tray) ∧
  ∃ F : Foot ((x.year v).rod a) U ((y.years w).rod b),
    F.lens.r = 1 ∧
    (∀ X p q, Z.rel p q ↔ (F.lens.clasp (F.src.cross X)).Tints p q) ∧
    (∀ u, F.lens.Pas (F.grade.v u) (F.src.cross (E.collect a.tray u))
      (x.deposit a a.tray u) (fun i => (y i).deposit (b i) a.tray u)) ∧
    (∀ A : Tokens, A ⊆ a.tray.kit.tokens → A.Plain →
      F.lens.Pas (F.src.cross (E.currency a.tray A)) (F.grade.v (deg A))
        (x.bill a A) (fun i => (y i).billAt (b i) a.tray A)) ∧
    (∀ c d f p h, F.Sail c d f p h ↔ telegram Z a b c d f p h)

end

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N} [Reamp.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {h : Hallway M g} {d : RankDress X.op M} {b : U.Branch V}
  {w : J → Look M Y} {p : Route I J X Y}

/-- Functorial movement on hearts, in the Travel criterion. -/
lemma carry (done : h.Done d b w p)
    {l k s G m n r}
    (air : (h.shift d b w p).Air l k s G m n r) :
    ∀ᶠ i in U.f, Carry (pipe h d b w p i) (b.over i) (m i) n := by
  filter_upwards [done, contests air] with i t c
  have ticket := t.printed.ticket _ _ c.accept
  exact ⟨c.src, c.tgt, _, ticket.one,
    fun X p' q => (h.tour_tracks ..).symm.trans (ticket.tracks_iff _ p' q),
    ticket.deposit, fun _ => ticket.bill,
    fun _ _ _ _ _ => (ticket.sail_iff ..).trans (h.tour_tracks ..)⟩



/-- Hypotheses of `Guilloche.angle` at the same facet. -/
lemma admitted (done : h.Done d b w p)
    {l k s G m n r}
    (air : (h.shift d b w p).Air l k s G m n r) :
    ∀ᶠ i in U.f, Crystal (b.over i) (fun j => (w j).special.comp (p i j).op) ∧
      (h.tour d (b.over i) w (p i)).Admits (b.over i) (m i) n := by
  filter_upwards [done, contests air] with i t c
  exact ⟨t.crystal, (t.printed.ticket _ _ c.accept).admits⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Direct
