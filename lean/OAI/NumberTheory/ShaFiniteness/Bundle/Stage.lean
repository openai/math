module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi

/-!
# Stage API

Length categories for FS. Import `OAI.NumberTheory.ShaFiniteness.Bundle.Stage`.

All in namespace `OAI.NumberTheory.ShaFiniteness`. Recommended `open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj`.

* `Stage/Defs`: `C : Stage`, `X : C.Obj`, `U : X.Cut`, `x : X`, `x ∈ U`.
  Cut membership literal, finite lattice ops literal, ≤ implicit element binder.
  `Cut.ext`, `Cut.mem_inf`, `Cut.mem_sup`. Underlying additive subgroup `U.sg`.

  `len U`, `gap U V` (U modulo intersection with V), `X.vol`.
  `[C.Full]` gives OAI.NumberTheory.HeckeWeil.AR `RankLat X.Cut`; infinite sup/inf are *not* literal.
  `[C.Strict]` gives strict length even without completeness.
* `Stage/Hom`: `f : X ⟶ₒ Y` (Hom, predicate is graph admissibility). CoeFun,
  `Hom.ext`, `map_add` etc, `f.toAdd` additive hom. `g.comp f`, `X.id`.
  `f.map U`, `f.comap V`, `f.ker`, `f.range`, `f.graph` cuts.
  `Hom.mem_map`: `y ∈ f.map U ↔ ∃ x ∈ U, f x = y` (use before rcases).
  `f.gc`, `Hom.map_le`. `Hom.rank`, `f.len_map`.


  `X ×ₒ Y` elements defeq Prod. `U.prod V` rectangle cut.
  Maps `X.fst Y`, `X.snd Y`, `X.inl Y`, `X.inr Y`, `f.prod g`,
  `f.prodMap g`.

  PP predicates: `X.IsCut P`; `IsHom X Y f` for admissibility of an ordinary
  function = IsCut graph. `U.isCut`, `f.isHom`, `IsCut.cut`.
  API for assembling admissibility via operations and logic. If defeq
  trouble try `without_expected_type` (to solve intermediate metavariables
  before unifying), explicit arguments.
* `Stage/Exact`: map/comap inequalities and identities, `Hom.gap_map`,
  injectivity/surjectivity. `e : X ≅ₒ Y` (Iso), `e.hom`. `X.transport e`,
  `X.transportIso e` change additive group along AddEquiv.
  `[C.Bounded]` means essentially small.
* `Stage/Sub`: `U.sub` (subtype elements), `U.quot`,
  `U.incl`, `U.proj`, `U.proj_eq_zero`, `U.proj_surjective`.
  `D.interval N` = (D.proj.map N).sub. `D.cls N` class map from N.sub.
  `f.restrict` codomain, `f.descend`, `f.subMap U V h`, `f.quotMap`,
  `f.intervalMap`.
* `Stage/Pi`: `C.pi A` for `A : ι → C.Obj`, `ι : Type` finite.
  `Obj.eval A i`, `Obj.single A i`, `Hom.pi`, `Hom.piMap`, `Cut.pi`.

### Tips

* Constructors returning objects with specific element types use
  `@[implicit_reducible]` to facilitate instance-level defeq, e.g.
  `(X ×ₒ Y)` vs `X × Y`, while keeping ordinary simp indexing fast.
  Thus for `p : X ×ₒ Y`, use Stage simp lemmas in preference to Prod lemmas.
  `change`, `rw`, `erw` may be needed to cross such a boundary.
  E.g. `simp` on `(x,y) ∈ U.prod V` may miss because the Membership argument
  is a Prod; try `rw [Cut.mem_prod]` or `simp -index only [Cut.mem_prod]`.
* Don't `simp [Hom.range]`, `simp [Hom.ker]`: reverse of
  `Hom.map_top`, `Hom.comap_bot`.
-/
