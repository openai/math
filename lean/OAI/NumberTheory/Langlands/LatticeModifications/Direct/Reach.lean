module
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden

/-! Generators followed through an inverse equivalence of Travel. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Direct

open Supply Emission

set_option backward.isDefEq.lazyProjDelta false


variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {U : UFrame I} {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
  {i j : Card U} {m n : S.Records} {G : Face}

open scoped Classical

/-- Each generator on the common roof becomes isomorphic to a generator on side j,
and via such isomorphisms each generating edge on the common roof becomes a
fractional expression in the generating edges on that side (in the `Span` sense). -/
lemma reach [EdenLaw] (step : i.tempo.Step j.tempo)
    (a : x.Age U p s {j} G n) (b : x.Age U p s {i, j} G m)
    (v : (x.stage U).Includes G n G m) (c : Seal.Mode) :
    ((x.stage U).hedge m G).Refuge (((x.stage U).scene G m).gen c) v.graph :=
  a.refuge b (Finset.subset_insert ..) ⟨j, by simp, by simpa using step.1⟩ v c

omit [Serre.Available] in
lemma ci {d : Deck U} (v : d.Valid) (ne : d.Nonempty) : U.CI :=
  let ⟨_, h⟩ := ne; (v.tempo _ h).ci

end OAI.NumberTheory.Langlands.LatticeModifications.Direct
