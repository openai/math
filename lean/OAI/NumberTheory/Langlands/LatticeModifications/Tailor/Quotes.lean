module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
public import OAI.NumberTheory.Langlands.Mor.Regular
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit

/-!
# Annual quotes

How to read every ordinary token word at a horizontal appointment.
Bridge the arithmetic kernel tag to the very arrow (`bill`) recording
earnings.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tailor

open Supply Dust Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} {W : WireSys B.N} {g : Foundry B S}

/-- This arrow is the arithmetic quotient at this positive chip word. -/
structure Releases (x : Tailor W) (g : Foundry B S)
    (m : (B.script S W).Record) (A : Badges)
    {Y} (f : Mor (x.wire ((g.mill m.tray).b.v A)) Y) : Prop where
  split : Mor.SplitEpi f
  ker (v) :
    (x.port v).tag (((x.a.eye v).eval.map f).ker) =
      (x.special v).sp (g.raw W m A)

structure Quotes (x : Tailor W) (s : g.Shop) (m : (B.script S W).Record) : Prop where
  chips : (s.chart x m).Valid m.tray.badges
  written : Written m.tray (s.chart x m).book ((x.actor s).gear m)
  pi {A} : A ⊆ m.tray.badges →
    x.Releases g m A ((s.chart x m).π A)
  bill {A : Tokens} : A ⊆ m.tray.kit.tokens → A.Plain →
    x.Releases g m (m.tray.base A) ((x.actor s).bill m A) ∧
    ArrowEq ((x.actor s).bill m A) ((s.chart x m).π (m.tray.base A))

variable {x : Tailor W} {m : (B.script S W).Record} {s : g.Shop}

private lemma deliver {A : Badges} {Y Z}
    (e : Y = Z) {f : Mor (x.wire ((g.mill m.tray).b.v A)) Y}
    (h : x.Releases g m A f) :
    x.Releases g m A (castArrow rfl e f) ∧ ArrowEq (castArrow rfl e f) f := by
  subst e
  exact ⟨h, .refl _⟩

theorem Key.quotes [PrintedKit] (k : x.Key s) (sound : m.Sound) : x.Quotes s m := by
  have v := k.shiny.valid m sound
  have w := PrintedKit.written k.shiny.toReady m sound
  have pi {A} (a : A ⊆ m.tray.badges) : x.Releases g m A ((s.chart x m).π A) :=
    ⟨⟨_, v.quotient.split a⟩, fun y => k.ker y _ _ sound a⟩
  refine ⟨v, w, pi, ?_⟩
  intro A sub plain
  have a : m.tray.base A ⊆ m.tray.badges := by
    rw [plain.base]
    exact plain.badges sound.names sub
  unfold Costume.bill Chart.bill
  split
  · exact deliver _ (pi a)
  · rename_i bad
    apply False.elim ∘ bad
    rw [plain.base]
    exact (w.page sub plain).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Tailor
