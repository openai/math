module

public import OAI.NumberTheory.Transcendence.Geo.Topos.CxSh

/-!
# Inverse systems of sites

`SiteTower.Coherent` is a criterion for continuity of cohomology, proved
in subsequent files. It is flexible enough to cover
* inverse limits of quasi-compact quasi-separated schemes (Zariski or
  étale sites);
* spectral inverse limits;
* comparison between a valuation space and a system of geometric sites.
See the docstrings for details.

"Tower" here does not imply countability: we use (directed) preorders as
index categories, not arbitrary cofiltered categories.

"Coherent" here expresses a property of the whole diagram. It **does not**
assume that any individual site (or morphism of sites) is coherent in the
usual sense.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v w

/-- Inverse system of sites with a cone (`tip` and `proj`). -/
structure SiteTower (I : Type w) [Preorder I] where
  obj : I → Site.{u}
  tip : Site.{v}
  step {i j : I} (h : i ≤ j) : Geom (obj j) (obj i)
  proj (i : I) : Geom tip (obj i)
  step_refl (i : I) : step (le_refl i) = Geom.id _
  step_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = (step h).comp (step h')
  step_proj {i j : I} (h : i ≤ j) : (step h).comp (proj j) = proj i

namespace Sh

variable {S : Site} {T : Site} {R : Site}

/-- All points of a sheaf, over all site points. -/
abbrev Total (U : Sh S) := Σ p, U p

namespace Piece

variable {f : Geom T S} {g : Geom R T} {U : Sh S} {V : Sh T} {W : Sh R}

/-- Total map associated to a piece. This is convenient for stating laws
without transporting between stalks. -/
def total (k : Piece f U V) : V.Total → U.Total :=
  fun x => ⟨_, k.app x.1 x.2⟩

theorem trans_total (k : Piece f U V) (l : Piece g V W) :
    (k.trans l).total = k.total ∘ l.total := rfl

theorem total_injective : Function.Injective (total (U := U) (V := V) (f := f)) := by
  intro k k' h
  refine ext fun p x => ?_
  have := congrFun h ⟨p, x⟩
  simpa [total] using this

theorem cast_total {f' : Geom T S} (h : f = f') (k : Piece f U V) :
    (h ▸ k : Piece f' U V).total = k.total := by
  cases h; rfl

end Piece
end Sh

namespace SiteTower

open Sh

variable {I : Type w} [Preorder I]

/-- Presentation of neighborhoods "under" a particular basis sheaf `U`
at stage `i`. These `V` are again basis sheaves, live at later stages,
and map to the inverse image of `U`. The three consistency conditions are:

* At each stage `j`, binary intersections of neighborhoods (fiber products
  over `U`) are neighborhoods.
* Simultaneous cofinality at points, with respect to an arbitrary chart
  at a stage and a refinement at the tip.
* If some neighborhoods (at various stages) jointly cover `U` at the
  tip, then there is a finite family of neighborhoods over these which is
  already a cover at a finite stage. (Formally we work with a sieve-like
  predicate instead of an arbitrary family.)

The neighborhood presentations at two different basis sheaves are completely
independent of each other. -/
structure Presentation (D : SiteTower.{u, v} I) (B : ∀ i, Sh.{u, 0} (D.obj i) → Prop)
    {i : I} (U : Sh.{u, 0} (D.obj i)) where
  N {j} (h : i ≤ j) : Type u
  V {j} {h : i ≤ j} (s : N h) : Sh.{u, 0} (D.obj j)
  map {j} {h : i ≤ j} (s : N h) : Piece (D.step h) U (V s)
  mem {j} {h : i ≤ j} (s : N h) : B j (V s)

  inter {j} {h : i ≤ j} (s t : N h) :
    ∃ (r : N h) (a : (V r).Hom (V s)) (b : (V r).Hom (V t)),
      (∀ p z, (map s).app p (a p z) = (map r).app p z) ∧
      (∀ p z, (map t).app p (b p z) = (map r).app p z) ∧
      (∀ p x y, (map s).app p x = (map t).app p y → ∃! z, a p z = x ∧ b p z = y)
  germ {j} (h : i ≤ j) (T : (D.obj j).Obj) (W : D.tip.Obj)
      (a : Piece (D.step h) U ((D.obj j).yon T))
      (b : Piece (D.proj j) ((D.obj j).yon T) (D.tip.yon W))
      (p : D.tip.pt) (x : D.tip.ptOver W p) :
    ∃ (k : I) (e : j ≤ k) (s : N (h.trans e))
      (c : Piece (D.step e) ((D.obj j).yon T) (V s))
      (d : ((D.proj k).pullSh (V s)).Hom (D.tip.yon W))
      (y : V s (D.proj k p)),
      (∀ z, a.total (c.total z) = (map s).total z) ∧
      (∀ q z, b.total ⟨q, d q z⟩ = c.total ⟨D.proj k q, z⟩) ∧
      d p y = x

  compact {j₀} (h₀ : i ≤ j₀) (r : ∀ {j} {h : i ≤ j}, N h → Prop)
      (stable : ∀ {j k} {h : i ≤ j} (e : j ≤ k)
        (s : N h) (t : N (h.trans e)) (c : Piece (D.step e) (V s) (V t)),
        (∀ z, (map s).total (c.total z) = (map t).total z) → r s → r t)
      (cover : ∀ (p : D.tip.pt) (x : U (D.proj i p)),
        ∃ (j : I) (h : i ≤ j) (s : N h) (y : V s (D.proj j p)),
          r s ∧ (map s).total ⟨_, y⟩ = ⟨_, x⟩) :
    ∃ (k : I) (e : j₀ ≤ k) (n : ℕ) (t : Fin n → N (h₀.trans e)),
      (∀ l, r (t l)) ∧
      (∀ (p : (D.obj k).pt) (x : U (D.step (h₀.trans e) p)),
        ∃ l y, (map (t l)).app p y = x)

def WithBasis (D : SiteTower.{u, v} I) (B : ∀ i, Sh.{u, 0} (D.obj i) → Prop) : Prop :=
  ∀ ⦃i U⦄, B i U → Nonempty (D.Presentation B U)

/-- Continuity criterion: presentations of neighborhoods at a family of basis
sheaves including (a representative of) the terminal sheaf at each stage. -/
def Coherent (D : SiteTower.{u, v} I) : Prop :=
  ∃ B, D.WithBasis B ∧ ∀ i, ∃ U, B i U ∧ ∀ p, Nonempty (Unique (U p))

def const (I : Type*) [Preorder I] (S : Site) : SiteTower I where
  obj _ := S
  tip := S
  step _ := Geom.id _
  proj _ := Geom.id _
  step_refl _ := rfl
  step_trans _ _ := (Geom.id_comp _).symm
  step_proj _ := Geom.id_comp _

end SiteTower

end OAI.NumberTheory.Transcendence
