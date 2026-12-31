module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.CartShow
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceRegalia
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Monocle

/-! # Regalia furnished for monochromatic settings -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply PIT DG

variable {I : Type} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

namespace PIT.Folio

variable [Serre.Available.{0}]
    {D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {o : Office M D}

lemma Monocle.lined [CastLaw] (m : F.Monocle o) {b}
    (s : F.bill.Stocked b) (v : (o.lease F.edict.st).Admits F.edict) :
    F.Lined m.setting :=
  fun split => ⟨_, m.tracks s v split⟩

lemma Monocle.linedWhole (m : F.Monocle o) (w : m.v.Whole) :
    F.Lined m.setting :=
  fun _ => ⟨_, (Monocle.bare w).toTracks⟩

end PIT.Folio

namespace Theme.Show
variable {S : Theme I} {U : UFrame I} (x : S.Show U)
  (k : Bench.Cart x.scenery.bench N) (F : Face) (m : S.Records) (c : Seal.Mode)

abbrev folio : Folio (x.machine m) Idle F :=
  ⟨x.edict m F, x.reader m F, x.hedge m F, x.scenery.stamp m F⟩

abbrev Costumed [Serre.Available.{0}] := (x.folio F m).Costumed k F.cone
abbrev Patron := (x.folio F m).Patron k F.cone c


variable {x k F m}

lemma pat_fair {c} {e} (p : x.Patron k F m c e) :
    x.Fair k c F m e := by
  refine ⟨p.open'.clear,p.carnival,?_,p.staffed⟩
  intro x y d g h t
  exact p.voice (.edge _) (.edge _) t

lemma pat_exists [RegaliaLaw N] [Serre.Available.{0}] [U.CI] (p : x.Costumed k F m) :
    ∃ e, x.Patron k F m c e := by
  have : (x.folio F m).U.CI := inferInstanceAs U.CI
  exact RegaliaLaw.patron p c

lemma hosts [RegaliaLaw N] [Serre.Available.{0}] [U.CI] (p : x.Costumed k F m) :
    x.Hosts k c F m :=
  (pat_exists c p).imp fun _ => pat_fair

end Theme.Show
end OAI.NumberTheory.Langlands.LatticeModifications
