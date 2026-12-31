module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Folio
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Snap.Develop
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WarmYear

/-! # Single session -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

namespace Album.Snap.Photo

variable {b : Album x U} {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo}
  {border : Legend.Patch l}

abbrev period (p₀ : a.Photo) := a.period p₀.g p₀.legend

namespace Session

open CategoryTheory.Langlands

lemma slots (h : p₀.Session border) : p₀.g.slots = {p₀.j} := h.active.slots

lemma nonempty (h : p₀.Session border) : p₀.g.Nonempty :=
  let z : p₀.g.slots.Nonempty := h.slots.symm ▸ Finset.singleton_nonempty _
  (Finset.image_nonempty (f := Prod.fst)).mp z

lemma fits (h : p₀.Session border) : Terrain.Fits p₀.g a.t := by
  obtain ⟨_, c, sub⟩ := h.clear
  exact c.fits.mono sub

lemma magic (h : p₀.Session border) : border.OpenAt p₀.legend a.t.venue :=
  h.active.magic _ _ h.active.eq

variable [LocalCore C] [SemTensor C] [TailTensor C] {dimmer : Finset ℕ → ℝ → ℝ}
  {fit : l.Quake → Prop} (bk : Backer b border dimmer fit)
include bk

lemma ground (h : p₀.Session border) : b.run.Ground :=
  (bk.licenses.wages h.clear.choose_spec.1.booked).ground

lemma bank (h : p₀.Session border) : p₀.period.Bank := by
  obtain ⟨_, c, sub⟩ := h.clear
  exact c.bank bk.licenses bk.ready h.nonempty sub h.slots.symm h.magic

variable [Pillar.SpringKit] [PeriodKit]

theorem opened {X} (h : p₀.Session border) (ok : p₀.stage.book.ok X) : (p₀.till X).Opened := by
  have z := (h.bank bk).toGood
  have w := bk.licenses.wages h.clear.choose_spec.1.booked
  have lamps : ∀ᶠ i in U.f, (a.paid.lamp i).Good :=
    .of_forall fun i => (w.ground.full i).toGood
  exact {
    bank := h.bank bk
    mild := mild
    one := ⟨_, h.slots⟩
    healthy := h.active.healthy ok
    tiler := h.active.tiler ok
    paint u := by
      have f : p₀.g.focus p₀.j u = u := by
        funext i
        have s : i.val.1 ∈ p₀.g.slots := Finset.mem_image_of_mem _ i.prop
        rw [h.slots, Finset.mem_singleton] at s
        rw [Face.focus_apply, ite_eq_left s]
      change a.t.sched.paint p₀.g (p₀.g.focus p₀.j u) = (p₀.stage.price X).pigment u
      rw [f, h.active.paint]
    mix := h.active.honest.mix
    lamps := lamps
    squeeze := Pillar.SpringKit.squeezed (z.warm w.deep) lamps mild
      h.active.honest.mix (PeriodKit.sound z).promotes
    acts := fun t _ => beam_acts w.ground p₀.legend t
  }

theorem registered {X n} (h : p₀.Session border) (ok : p₀.stage.book.ok X)
    (ci : U.CI) (age : ∃ d, b.run.years.Age U b.run.buttons n d p₀.g a.m)
    (dim : n p₀.j = S.clock.totalDim) :
    b.run.Registered (p₀.till X) n where
  ground := h.ground bk
  opened := h.opened bk ok
  ci := ci
  age := age
  actual := h.clear.choose_spec.1.actual bk.ready p₀.legend
  dim := by
    change p₀.B.P.O.dim = p₀.g.light n
    rw [Face.light, h.slots, Finset.sum_singleton, dim, h.active.honest.dim]

end Session
end Album.Snap.Photo
end OAI.NumberTheory.Langlands.LatticeModifications.Author
