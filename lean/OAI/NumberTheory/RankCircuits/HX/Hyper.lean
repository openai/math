module

public import OAI.NumberTheory.RankCircuits.HX.Finite
public import OAI.NumberTheory.RankCircuits.HX.Join

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.HX
open OAI.NumberTheory.RankCircuits.HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {C : HX G} {s : Obs G} {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj} {A B : I → C.Obj}


/-!
## Synopsis

`I` is an internal index, universe level 0. `G.Small I` means
hyperfinite with cardinal moderate for the scale G.

```
Πₕ i, A i        product (also direct sum) object
⋀ₕ i, U i        meet of subspaces
⋁ₕ i, U i        join of subspaces
∑ₕ i, f i        sum of morphisms
```

Semantics on legal families (terms don't require legality to typecheck).

At any precision `s` we have e.g. `x.eval i` for x in a product. To
actually have product/sum semantics at `s`, use `[s.q.Small I]`.
For s = ⊤ this is the same as `G.Small I`. In general, it implies
`G.Small I` (`have := s.small I`) but it's handy to have both instances.
So with `[s.q.Small I]` too:

```
x.eval i          evaluation
El.pi x           tuple
∑ₑ i, x i         sum of elements
```
-/

/-!
Subspaces obey element semantics including `⋀ₕ` (membership = ∀)
and `⋁ₕ` (membership = exists legal tuple with given sum). See also
`Sub.lift_join` for selecting in families.

```
Sub.pi U          product of subspaces
Sub.meet U        ⋀ₕ notation
Sub.join U        ⋁ₕ notation

Hom.eval A i      projection
Hom.single A i    injection
Hom.diag I X      diagonal
Hom.codiag I X    folding sum
Hom.pi f          map into product
Hom.copi f        map from product
Hom.block f       coordinatewise map
Hom.sum f         ∑ₕ notation
```

For future reference, dimensions will also satisfy product formulas.

## Techniques

`ext` reduces equality of subspaces or maps to element tests.
Also reduces equality of product elements to coordinate equality.

The basic membership and evaluation lemmas are generally simp;
also `hx_mem` for e.g. `Sub.mem_join`. To discharge legality
premises use `simp (disch := licit)` (`licit` is a variant of
`legal` changing transparency and handling autoParam).
Or `simp (disch := first | assumption | licit)` etc.

Many lemmas mark legality arguments with defaults, so
e.g. `rw [El.eval_pi]`, `(Sub.mem_pi ..).mp hx`.
Sometimes you have to specify all explicit non-default args.
E.g. `rw [f.apply_sum]`, not `rw [Hom.apply_sum]`.
`simp [lemma]` works differently and can sometimes also need `@lemma`
(with discharger). With `apply` it's usually better to `refine`.
-/

example (f : ∀ i, X ⟶ₕ A i) (hA : Legal A) (hf : Legal f)
    (x : X.El s) (i : I) : (Hom.pi f x).eval i = f i x := by
  rw [Hom.eval_pi]


example (f : ∀ i, X ⟶ₕ A i) (hA : Legal A) (hf : Legal f)
    (g : Y ⟶ₕ X) :
    (Hom.pi f).comp g = Hom.pi (fun i => (f i).comp g) := by
  ext; simp (disch := licit)

example (U : I → X.Sub) (W : X.Sub) (hU : Legal U)
    (h : ∀ i, U i ≤ W) : (⋁ₕ i, U i) ≤ W :=
  Sub.join_le h

example [s.q.Small I] (x : (Πₕ i, A i).El s)
    (U : ∀ i, (A i).Sub) (hA : Legal A) (hU : Legal U)
    (hx : x ∈ₕ Sub.pi U) (i : I) : x.eval i ∈ₕ U i :=
  (Sub.mem_pi ..).mp hx i

example (f : X ⟶ₕ Y) (U : I → X.Sub) (hU : Legal U) :
    f.image (⋀ₕ i, U i) ≤ ⋀ₕ i, f.image (U i) := by
  rw [Sub.le_iff]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
  rw [Sub.mem_meet] at hx ⊢
  exact fun i => f.mem_image_of_mem (hx i)

example (f : (Πₕ i, A i) ⟶ₕ X) (hA : Legal A)
    (h : ∀ i, f.comp (Hom.single A i) = 0) :
    f = 0 := by
  refine Hom.pi_left_ext ?_
  intro i
  rw [h]; ext; simp


/-!
## By file

* `Pi`: `Obj.pi`, `Hom.eval`, elements.
* `Meet`: `Sub.pi`, `Sub.meet`, `Hom.diag`.
* `PiMap`: `Hom.pi`, `Hom.block`, `Hom.single`, images and preimages.
* `Codiag`, `WirePi`, `DescPi`: wires-level products, sums, external
  maps (`Descends`) and `Hom.codiag`.
* `Sum`: elements, sums, `Sub.sum_mem`, `Hom.apply_sum`.
* `SumHom`: sums on morphisms, `Hom.copi`, `Hom.pi_left_ext`.
* `Join`: `Sub.join`, `Sub.lift_join`, images and preimages.

## External

Product wire is `Wire.pi`, denominator `Zone.pi`, defeq.
Numerator is `Zone.pi` when family legal (`Obj.pi_num`).
Zone of product subspace: `Sub.zone_pi`.
Maps as expected: e.g. `Hom.eval A i` is `(Descends.eval A i).hom`
for `Wire.eval`.
Sum notation `∑ₚ i, x i` on pins.
-/

end
