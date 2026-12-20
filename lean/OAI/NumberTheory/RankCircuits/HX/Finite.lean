/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.HX.Leak

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096
variable {G : Scale} {C : HX G} {X Y Z : C.Obj}

/-!
## Objects, subspaces, elements

Every HX object `X` has a type `X.Sub` of subspaces. Think modules;
no complements in general. Modular lattice with additive length `dim`
valued in `G.R`.

Choose an observation precision `s : Obs G`. Evaluate `X` at `s`:
`X.El s` is an actual abelian group of elements. Subspaces evaluate
as actual additive subgroups. This semantics applies to all the
operations below (including quotient, kernel, etc.). In this guide,
"subspace" does not mean an arbitrary subgroup; it's a member of
`X.Sub`.

```
U V : X.Sub
x : X.El s
x ∈ₕ U                -- membership
U.dim                 -- length
X.dim                 -- length of top
U.leak V              -- U.dim - (U ⊓ V).dim
U ⊆[s] V              -- inclusion at s
U ≡[s] V              -- both inclusions at s
U ≤ V                 -- inclusion at all s (defeq)
U ≤ V ↔ U ⊆[⊤] V      -- enough at the finest
```

Membership notation `x ∈ₕ U` is a macro `U.contains x`: RHS needs
to be elaboratable by itself. E.g., annotate `(⊥ : X.Sub)`. Also
binder `∃ x ∈ₕ U, ...`.

Crucial detection principle: inclusion at `s` iff
`s.Vanish (U.leak V)`. At the finest precision `⊤` this means
zero; in general means tiny at scale `s.q` after dividing by
`s.unit`. Thus we can strictify at any precision on demand,
without changing types.
-/

variable {s : Obs G}

example (U V : X.Sub) : U ⊆[s] V ↔ s.Vanish (U.leak V) := Obj.Sub.leAt_iff_vanish

example {U V : X.Sub} (h : U ≤ V) (x y : X.El s) (hx : x ∈ₕ U) (hy : y ∈ₕ V) :
    x + y ∈ₕ V :=
  V.add_mem (h hx) hy

/-!
## Maps, products, relations

```
f : X ⟶ₕ Y               -- actual additive functions at all precisions
f x : Y.El s              -- x needs its precision inferable
X ×ₕ Y : C.Obj            -- biproduct, pairs of elements
x.pair y
z.fst, z.snd

f.image U
f.preimage V
f.range
f.ker
g.comp f

R : (X ×ₕ Y).Sub          -- additive relation
R.dom, R.range
R.inv
R.vert, R.ker
S.after R                 -- composite
R.pair S                  -- same input
U.prod V                  -- product of subspaces
R.relImage U
R.relPreimage V
f.graph
R.IsGraph s               -- total and single-valued on elements at s
R.toHom (h : R.IsGraph ⊤)
```

Map constructors: `Hom.id X`, `g.comp f`, `f.pair g`, `f.prod g`,
`f.copair g`, `Hom.fst X Y`, `Hom.snd`, `Hom.inl`, `Hom.inr`,
`Hom.swap`, `Hom.plus`, AddCommGroup ops, factor/restriction below, etc.
-/

/-!
## Element chasing

`ext` for equality of subspaces or maps tests on elements at ⊤.
For pairs split into fst snd. For inclusion you can `intro s x hx`;
or `rw [Obj.Sub.le_iff]` for top only. `Obj.Sub.leAt_iff`,
`Obj.Sub.eqAt_iff`, `Hom.ext_iff`, etc. Simp normalizes using
obvious element semantics. `simp [hx_mem]` for more aggressive,
including existentials. `Obj.El.exists_pair` and `Obj.El.forall_pair`
for splitting quantified pairs. Membership lemmas named `mem_inf`,
`mem_prod`, `mem_after`, etc., in matching namespace (e.g.,
`Obj.Sub.mem_inv`, `Hom.mem_image`). As usual use care e.g. with
`simp [Hom.range]` when the opposite direction is a simp lemma; prefer
`hx_mem` or targeted rewrites.
-/

example (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) :
    (Hom.fst Y Z).comp (f.pair g) = f := by
  ext; simp

example (f : X ⟶ₕ Y) : f.graph.vert = ⊥ := by
  ext; simp [eq_comm]

example (f : X ⟶ₕ Y) (U : X.Sub) (x : X.El s) :
    x ∈ₕ U → f x ∈ₕ f.image U := f.mem_image_of_mem

example (R : (X ×ₕ Y).Sub) (S : (Y ×ₕ Z).Sub) :
    (S.after R).dom ≤ R.dom := by
  intro t x
  simp [hx_mem]
  rintro _ y h _
  exact ⟨y,h⟩

example (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) (V : (Y ×ₕ Z).Sub) :
    (f.pair g).preimage V = (g.pair f).preimage V.inv := by
  ext; simp

/-!
## Rank, leak

See `Image`, `Factor`, `Leak`, `Sub`. Besides rank-nullity
`f.dim_inf_ker_add_image U` and `f.dim_ker_add_range`, there's the
quantitative adjunction `f.leak_image U V`. Many operations contract
leak (e.g. image through a fixed relation); also the general comparison
principle `Obj.Sub.leak_le`.

`f.Injective`, `f.Surjective`, `f.Bijective` on actual elements,
testable at ⊤, dimension criteria. Also `f.inv h`, `f.monoLift g ..`,
`f.epiDesc g ..`.
-/

example (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = U.leak (f.preimage V) := f.leak_image U V

/-!
## Subquotients

```
U.obj : C.Obj           -- subobject
U.quo : C.Obj           -- quotient
U.inc : U.obj ⟶ₕ X
U.proj : X ⟶ₕ U.quo

f.restrict U
f.corestrict V h
f.desc U h
f.subMap U V h          -- restriction to subobjects
f.quoMap U V h          -- descends to quotients
```

`U.inc_injective`, `U.inc_range`, `U.proj_surjective`, `U.proj_ker`, etc.
See `Quotient`.
-/

example (U : X.Sub) : U.proj.comp U.inc = 0 := by ext; simp

example (U : X.Sub) : U.inc.ker = ⊥ := U.inc_injective.ker

/-!
## Legality

Everything works in legal families (at fixed precision for elements).
`legal` tactic supports basic operations. As usual predicates like
inclusion itself aren't necessarily legal (it is not legal to branch
on a test of whether a legal scalar vanishes), but function types
with these proof arguments work fine.

Selections in legal families indexed by any `I`, internal type
`NSA.Obj` with `Testable I`: e.g. if `x` is in `R.dom`, choose a
`y` legally. See `Obj.Sub.lift_dom`, `Hom.lift_image`,
`Hom.lift_range`, `Zone.lift_image`.
-/

example :
    Legal (fun (A B : C.Obj) (f : A ⟶ₕ B) (U : A.Sub) (V : B.Sub) =>
      (V ⊓ f.image U).dim + V.leak (f.image U)) := by legal

example {I : Obj.{0}} [Testable I] (U : I → X.Sub) (hU : Legal U)
    (y : ∀ i, (U i).quo.El s) (hy : Legal y) :
    ∃ x : I → X.El s, Legal x ∧ ∀ i, (U i).proj (x i) = y i :=
  Hom.lift_range (fun i => (U i).proj) y (by simp [Hom.Surjective.range])

/-!
## Wires

Underlying structure for connections to external models. See
`Basic`, `Wire`, `Zone`, `ZoneDim`, `Pin`.

```
A B : Wire                -- internal abelian groups, level 0
f : A ⇾ₕ B                -- internal hom
x : C.Pin s A             -- wire elements at s
U : C.Zone A              -- distinguished subgroups
C.act f x : C.Pin s B     -- wire maps induce additive maps

U.image f, U.ker f
U.prod V
U.whereIn f V             -- restrict to preimage
```

Internal groups and maps usable with `★`, `standardize`. E.g., use
`★` and the shadow name for `A` will have type `StdWire`, which is just
a bundled small abelian group; `f` shadows as `A →+ B`. But
`C.Pin s A` is **not** `A`; it is an HX element-group.

Every object literally consists of a wire and a numerator and
denominator zone; see `Object`, `Sub` and `External`.

```
X.wire
X.num : C.Zone X.wire
X.den : C.Zone X.wire
X.le : X.den ≤ X.num

X.view p h : X.El s       -- from p : C.Pin s X.wire, h : p ∈ₕ X.num

U : X.Sub                 -- interval object
U.zone : C.Zone X.wire
U.lo : X.den ≤ U.zone
U.hi : U.zone ≤ X.num
```

Every element has this form: `induction x using Obj.El.ind`. Also
`Obj.lift_view` in legal families. On views equality is membership of
difference in denominator, and subspace membership is membership in
its zone (`simp`, `Obj.view_eq`, `Obj.Sub.view_mem`).

For wire maps `f`, if `h : Descends X Y f` (carries numerators and
denominators), then `h.hom : X ⟶ₕ Y`, evaluating on views in the
obvious way. `h.zone_image`, `h.zone_preimage`. `Obj.hull`: intersect
zone with numerator and take image as subspace. `Zone.obj`: zone as
object (denominator ⊥); `Zone.val` extracts wire element.

Object products are literally componentwise (wire, num, den);
`U.obj` literally changes just the numerator, `U.quo` just denominator.
`U.inc`, `U.proj` from wire identity, e.g. `U.desc_proj.hom`.
-/

/-!
## Roadmap

Organization of finitary files:

* `Obs`, `ObsOrder`: Observation units. `Wire` for external linear algebra.
* `Basic`: HX itself, fields for wire elements, zones, semantics
  (including hyperproducts), dimension.
* `Pin`, `Zone`, `ZoneDim`: wires-level elements, operations, dimensions.
* `Object` for objects and elements; `Sub` for subspaces, lattice.
* `External` descending wire maps; `Prod` binary products.
* `Rel` relations (including lifting lemma); `Graph` functional ones.
* `Hom`, `Image`, `Factor`: morphisms, kernels/images/rank-nullity, etc.
* `Quotient` subobject/quotient. `Leak` estimates.

Other files (later) for hyperproducts, additional structure e.g.
roll action and Q hypothesis, automation.
-/

end
