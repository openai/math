module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.RankEcho.Echo

/-! Eventual-exact realization of wire systems. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open Filter
open scoped Ac

variable {C : Ac} [Tensor C] {I : Type*}

/-- A realization preserving all PP operations, ranks, and cylinders,
correct along `l` for each operation individually. -/
structure Echo (S T : WireSys C) (l : Filter I) where
  cut : ∀ X, RankEcho l (S.pred X) (T.pred X)
  map {X Y} (f : Mor X Y) (p : S.pred X) :
    ∀ᶠ i in l, (cut _).rep (S.map f p) i = T.map f ((cut _).rep p i)
  pre {X Y} (f : Mor X Y) (p : S.pred Y) :
    ∀ᶠ i in l, (cut _).rep (S.pre f p) i = T.pre f ((cut _).rep p i)
  cyl (Y : C) {X} (p : S.pred X) :
    ∀ᶠ i in l, (cut _).rep (S.ten.cyl Y p) i = T.ten.cyl Y ((cut _).rep p i)

namespace Echo

variable {S T : WireSys C} {l : Filter I} (e : S.Echo T l) {X Y : C}

abbrev rep := (e.cut X).rep

lemma lcyl (X : C) (p : S.pred Y) :
    ∀ᶠ i in l, e.rep (S.ten.lcyl X p) i = T.ten.lcyl X (e.rep p i) := by
  filter_upwards [e.map (tBraid Y X).hom _, e.cyl X p] with i m c
  rw [c] at m
  exact m


include e in
lemma mass_eq [l.NeBot] (X : C) : S.mass X = T.mass X := by
  obtain ⟨i,hi,h⟩ := (((e.cut X).rank ⊤).and (e.cut X).top).exists
  rw [h] at hi
  exact hi.symm

end Echo
end OAI.NumberTheory.Langlands.WireSys
