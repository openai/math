module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert

/-!
# Reading a chip solo

Extra check: if examining a subword which uses only one side,
and we express its gallery as ordinary (both orders equal
to that side's), we can really use the very same site recipe there,
even though formally it's another quake!
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

lemma site_songs_solo (x : q.Site s) (g t m) :
    let y : (q.solo s).Site s := ⟨x.string, x.label⟩
    (y.offset g).songs t m = (x.offset g).songs t m := by
  intro y
  have traj (d : S.Dial) (b) : (y.offset g).traj d b = (x.offset g).traj d b := by
    cases b <;> rfl
  funext j r
  unfold Site.songs
  rw [traj]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
