module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Till.Draw

/-!
# Matching locators on the photo rim
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author.Album

open Lander Supply Filter Custodian
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b b' : Album x U} {a : b.Snap}
    {Z : Finset ℕ} {σ : Type} {g : Face} {G : Legend l a.y Z σ}
    {T : Wall.Roster} {H : Wall.Shape T} {J : Wall.Counter H g} {w : G.O.Prices J}

namespace Snap

open Period

variable (a b' g G)

abbrev mount : (a.period g G).Mount (a.resize b').holder :=
  let y := (a.resize b').period g G
  ⟨y.lit,y.c,y.booklet,y.W⟩

private def place (i : I) (d : Fleet R p) (e : ℝ) (α : Badges) :
    Locator ((b.run.years.machine a.m).bench i) G.O.S (((a.period g G).b i).v α) where
  lock := P.win.locker e
  acct := (x.replay (a.m i) e (a.flap i)).purse a.t (d.ore S) G α

lemma paired (h : b.ExtendsTo b') :
    (a.period g G).Paired (a.mount b' g G) := by
  filter_upwards [h.year] with i eq α
  change place a g G i b.H (b.e i) α = place a g G i b'.H (b'.e i) α
  rw [eq,h.fleet]

private lemma eyes (h : b.ExtendsTo b') (o : P.win.SideOpen)
    {e f} (eq : e = f) :
    ∃ t : PIT.Lamp.Prefix (P.win.pay b.W e).lamp (P.win.pay b'.W f).lamp (b.W / b'.W) 1,
      ∀ {X} (E : (P.win.locker e).c.Cut X),
        t.dial.copy t.eq ((P.win.pay b.W e).showCut E) =
        (P.win.pay b'.W f).showCut
          (copyCut (P.win.locker e) (P.win.locker f) E) := by
  cases eq
  obtain ⟨t,k⟩ := o _ _ e h.pos h.le
  exact ⟨t,fun E => by rw [copyCut_self]; exact k E⟩

lemma twin (h : b.ExtendsTo b') (o : P.win.SideOpen) :
    (a.drop g G w).Twin (a.mount b' g G) where
  paired := a.paired b' g G h
  wide := h.le
  mask := rfl
  eye := h.year.mono fun _ eq => eyes b' h o eq

end Snap

omit [GenericKit.{0}] in
theorem rimLaw [Period.Till.DrawLaw] : RimLaw := by
  constructor
  intro F _ _ S p l I U K _ E s P _ L R C _ _ _ _ D x b b' a Z σ g G T H J w
    o h left right
  exact Period.Till.DrawLaw.shared (a := a.drop g G w) (w := (a.resize b').paid)
    (g := (a.resize b').holder) (k := a.mount b' g G) (u := (a.resize b').sun)
    left right (a.twin _ _ _ h o)

end OAI.NumberTheory.Langlands.LatticeModifications.Author.Album
