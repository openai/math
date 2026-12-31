module

public import OAI.NumberTheory.Langlands.PPLength

/-!
# Observations: specializing a linear predicate system

For instance, one has generic predicates on bundles and a finite-duration window at
a place. When specializing generic predicates on the window we typically have
preservation of incidence along integral arrows and length a fixed multiple of rank,
but NOT preservation of intersections or sums.
We axiomatize this. Compare e.g. arithmetic specialization in Paper I
and window PP rank tests in Paper II.

We use a common additive category `C` of base wires and arrows, but two different
systems of predicates and operations over it. E.g. the arrows might be all bundle
maps, or just rational matrices, etc. (Use pullback of systems freely.) For
observations (`Obs`) the systems are each ranked. We can also separate the map
itself (`SpMap`) and scaling of lengths (`SpMap.Scales`); this can be useful e.g.
with multiple lengths or to admit lengths that vanish on some nonzero predicates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u
variable {C : Ac.{u}}

/-- Specialization preserving incidence and endpoints (without lengths). -/
structure SpMap (S T : RawPP C) where
  sp : ∀ {X}, S.pred X → T.pred X
  sp_bot {X} : sp (⊥ : S.pred X) = ⊥
  sp_top {X} : sp (⊤ : S.pred X) = ⊤
  inc {X Y} (f : Mor X Y) {p q} :
    S.map f p ≤ q → T.map f (sp p) ≤ sp q

attribute [simp] SpMap.sp_bot SpMap.sp_top

/-- Scaling of lengths by a specialization map. -/
def SpMap.Scales {G : Type} [AddCommGroup G] [Mul G] {S T : RawPP C}
    (o : SpMap S T) (L : S.Length G) (M : T.Length G) (s : G) : Prop :=
  ∀ {X} (p : S.pred X), M (o.sp p) = s * L p

/-- A specialization map scaling ranks. -/
structure Obs {G : Type} [AddCommGroup G] [Mul G] [PartialOrder G]
    (S T : RankPP C G) extends SpMap S.toRawPP T.toRawPP where
  scale : G
  nonneg : 0 ≤ scale
  len {X} (p : S.pred X) : T.len (sp p) = scale * S.len p

end OAI.NumberTheory.Langlands
