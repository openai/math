module

public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-! # Resolution-to-isomorphism -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG _root_.CategoryTheory

namespace Scene

theorem At.iso_of_resolves [SealLaw] {ι : Type} {L : Lab ι}
    {A B : Scene L} {m : Seal.Mode}
    {e : A.seed.Map B.seed} {r : ℝ}
    {f : (A.sec m).C ⟶ (B.sec m).C}
    (h : A.At m (B.sec m).P.price ((B.gen m).pre e) r f)
    (a : A.Ready) (b : B.Ready)
    (t : A.Tiny m)
    (s : (B.gen m).Resolves e) :
    IsIso f := by
  have := (h.shows (tube_nonempty L).choose_spec).reflectsIsomorphisms
  obtain ⟨Z,⟨p⟩,⟨q⟩⟩ := s.complete _ _ h.gen.some (t.faithful h.shows)
  exact a.iso_of_split b e h _ p q

end Scene

namespace Theme.Show
open Supply

theorem Sale.iso_of_resolves [Lab.BookLaw] [SealLaw]
    {I : Type} {U : UFrame I} {S : Theme I}
    {x : S.Show U} {F : Face} {m n : S.Records} {c} {r}
    (h : x.Sale c F m F n r) (t : (x.scene F m).Tiny c)
    (s : ((x.scene F n).gen c).Resolves (h.includes.seeds F.plainHead.eff)) :
    IsIso (x.next c F m F n) := by
  have k := h.admit.at_here
  rw [x.cast_eq c h.includes] at k
  exact k.iso_of_resolves h.source.ready h.target.ready t s

end Theme.Show


open PIT

theorem eveningLaw [Lab.BookLaw] [SealLaw] [CanvasLaw] [CastLaw]
    [ZenithLaw] [EdenLaw] : EveningLaw where
  incl_iso a b _ j cf sale :=
    sale.iso_of_resolves ((ZenithLaw.polished a).toProduction.valid.tiny _)
      (a.refuge b j cf sale.includes _).resolves

end OAI.NumberTheory.Langlands.LatticeModifications
