module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch.Outlook
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tatted.TattedRect

/-!
# Pushing a Lookout to a higher level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}


open ArithmeticShtukas Dawnfold Slot
open scoped Ac
variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {X Y : WireSys B.N}

abbrev Pier.restrict (e : X.Emb Y) (r : Pier S Y) : Pier S X :=
  ⟨r.o, r.l, r.turn.comp e⟩

variable {D : Type} (e : X.Emb Y) (rs : D → Pier S Y)

lemma raiseLookout (h : ∃ b : Lookout (Pier.restrict e ∘ rs), b.Ok) :
    ∃ b : Lookout rs, b.Ok := by
  obtain ⟨b,h⟩ := h
  let c : Lookout rs := {
    W := b.W
    tuner := b.tuner
    ban := b.ban
    tie := e.spec.comp b.tie
    slip := b.slip
  }
  have drv (s) (d) (hy : s.Ready (rs d).l) : (c.view s).Drives (c.row d) := by
    obtain ⟨hr,⟨hv,hs,hz⟩,hh⟩ := h.drives s d hy
    exact ⟨hr,⟨hv,hs,hz⟩,hh⟩
  refine ⟨c, ?_, drv, ?_⟩
  · intro s y z w hw
    exact (h.repeats s hw).emb e
  · intro s f x
    obtain ⟨L,hL⟩ := h.sees s f x
    exact ⟨L, fun d y z => ⟨drv s d y, (hL d y z).clear, (hL d y z).plays⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch

open Twilight
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]

abbrev pierAt (a : Watch W T) (M : T.Lock) (d : Dusk.Entry W T) :
    Pier (B := W.bg) S M.unary where
  o := d.o
  l := d.l
  turn := (a.sheet d.donor).still.comp M.unarySub.incl

lemma Outlook.heights [VelocityKit.{0}] {a : Watch W T}
    (h : a.Outlook) {M : T.Lock} (m : M.H ≤ (gal W T).H)
    {D : Type} (z : D → Dusk.Entry W T) :
    ∃ b : Lookout (a.pierAt M ∘ z), b.Ok := by
  let e : (gal W T).unary.Emb M.unary := WireSys.Sub.inclusion (T.atLevel_anti m)
  exact raiseLookout (B := W.bg) e _ (h z)

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Watch
