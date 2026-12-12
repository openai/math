module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Transfer

Transfer on singular cohomology for a finite covering map, by summing
over all lifts of a simplex. Compute composites with pullback in
the torsor case. (Only simple transitivity of the given family of maps
on each fiber is needed, not any group structure.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti.Transfer

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {f : C(X, Y)} {m n : ℕ}

theorem unique_lift (hf : IsCoveringMap f)
    (s : C(simplex n, Y)) (z : simplex n) (x : X) (e : f x = s z) :
    ∃! t : C(simplex n, X), t z = x ∧ f.comp t = s := by
  have : ContractibleSpace (simplex n) :=
    (BarycentricSimplex.convex _).contractibleSpace ⟨_, z.property⟩
  have : LocallyPathConnectedSpace (simplex n) :=
    (BarycentricSimplex.convex _).locallyPathConnectedSpace
  obtain ⟨t, ⟨he, ht⟩, hu⟩ := hf.existsUnique_continuousMap_lifts s z x e
  exact ⟨t, ⟨he, ContinuousMap.ext (congrFun ht)⟩, fun u h =>
    hu u ⟨h.1, congrArg (⇑) h.2⟩⟩

abbrev Lift (f : C(X, Y)) (s : C(simplex n, Y)) :=
  {t : C(simplex n, X) // f.comp t = s}

def atPoint (s : C(simplex n, Y)) (z : simplex n) :
    Lift f s → {x // f x = s z} :=
  fun t => ⟨t.val z, DFunLike.congr_fun t.property z⟩

theorem atPoint_bijective (hf : IsCoveringMap f) (s : C(simplex n, Y)) (z) :
    Function.Bijective (atPoint (f := f) s z) := by
  constructor
  · intro t u e
    exact Subtype.ext ((unique_lift hf s z _ (atPoint s z u).property).unique
      ⟨congrArg Subtype.val e, t.property⟩ ⟨rfl, u.property⟩)
  · intro x
    obtain ⟨t, ⟨he, ht⟩, -⟩ := unique_lift hf s z x x.property
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩

def restr (s : C(simplex n, Y)) (a : C(simplex m, simplex n)) :
    Lift f s → Lift f (s.comp a) :=
  fun t => ⟨t.val.comp a, congrArg (·.comp a) t.property⟩

theorem restr_bijective (hf : IsCoveringMap f)
    (s : C(simplex n, Y)) (a : C(simplex m, simplex n)) :
    Function.Bijective (restr (f := f) s a) :=
  ((atPoint_bijective hf _ (vertex 0)).of_comp_iff' _).mp
    (atPoint_bijective hf s (a (vertex 0)))

class Sheeted (f : C(X, Y)) : Prop where
  covering : IsCoveringMap f
  finite (y : Y) : Finite {x // f x = y}

section Sheeted

variable {A : Type} [AddCommGroup A] (f) [Sheeted f]

local instance enum (s : C(simplex n, Y)) : Fintype (Lift f s) := by
  have := Sheeted.finite (f := f) (s (vertex 0))
  have := Finite.of_injective _ (atPoint_bijective (Sheeted.covering (f := f)) s (vertex 0)).1
  exact Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
def trTerm : ∀ i, (cochain A X).E i →+ (cochain A Y).E i
  | .ofNat _ => {
    toFun := fun c s => ∑ t : Lift f s, c t.val
    map_zero' := funext fun _ => Finset.sum_const_zero
    map_add' := fun _ _ => funext fun _ => Finset.sum_add_distrib }
  | .negSucc _ => 0

set_option backward.isDefEq.respectTransparency false in
/-- Cochain transfer by summing over lifts. -/
def tr : cochain A X ⟶ₖ cochain A Y where
  f := trTerm f
  comm {i j} h c := by
    subst j
    cases i with
    | negSucc _ => rw [Subsingleton.elim c 0]; simp
    | ofNat n =>
      funext s
      change C(simplex (n+1), Y) at s
      change C(simplex n, X) → A at c
      change altSum (fun i : Fin (n+2) => ∑ t : Lift f (s.comp (face i)), c t.val) =
        ∑ t : Lift f s, altSum (fun i => c (t.val.comp (face i)))
      unfold altSum
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      exact (Fintype.sum_bijective _ (restr_bijective Sheeted.covering s (face i))
        _ _ (fun _ => rfl)).symm

set_option backward.isDefEq.respectTransparency false in
theorem tr_eval (c : (cochain A X).E n) (s : C(simplex n, Y)) :
    (tr f).f n c s = ∑ t : Lift f s, c t.val := rfl

set_option backward.isDefEq.respectTransparency false in
theorem tr_pull (d : ℕ) (hd : ∀ y : Y, Nonempty ({x // f x = y} ≃ Fin d)) :
    (tr f).comp (pull A f) = d • Cx.Hom.id _ := by
  refine Cx.Hom.ext fun i c => ?_
  cases i with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    funext s
    change C(simplex n, Y) at s
    change C(simplex n, Y) → A at c
    change ∑ t : Lift f s, c (f.comp t.val) = d • c s
    rw [Finset.sum_congr (g := fun _ => c s) rfl (fun t _ => congrArg c t.property),
      Finset.sum_const, Finset.card_univ, Fintype.card_congr ((Equiv.ofBijective _
        (atPoint_bijective Sheeted.covering s (vertex 0))).trans (hd _).some), Fintype.card_fin]

variable {ι : Type*} (u : ι → C(X, X))

private def fiber (he : ∀ i x, f (u i x) = f x) (x : X) :
    ι → {z // f z = f x} :=
  fun i => ⟨u i x, he i x⟩

omit [Sheeted f] in
private theorem fiber_bijective (he : ∀ i x, f (u i x) = f x)
    (ht : ∀ x z, f x = f z → ∃! i, u i x = z) (x : X) :
    Function.Bijective (fiber f u he x) := by
  constructor
  · intro i j e
    exact (ht x _ (he j x).symm).unique (congrArg Subtype.val e) rfl
  · intro z
    obtain ⟨i, hi, -⟩ := ht x _ z.property.symm
    exact ⟨i, Subtype.ext hi⟩

variable [Fintype ι]

set_option backward.isDefEq.respectTransparency false in
theorem pull_tr (he : ∀ i x, f (u i x) = f x)
    (ht : ∀ x z, f x = f z → ∃! i, u i x = z) :
    (pull A f).comp (tr f) = ∑ i, pull A (u i) := by
  refine Cx.Hom.ext fun i c => ?_
  cases i with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    funext s
    change C(simplex n, X) at s
    let ev : (cochain A X ⟶ₖ cochain A X) →+ A := ⟨⟨fun g => g.f n c s, rfl⟩, fun _ _ => rfl⟩
    change ∑ t : Lift f (f.comp s), c t.val = ev _
    rw [map_sum]
    symm
    let b (i : ι) : Lift f (f.comp s) :=
      ⟨(u i).comp s, ContinuousMap.ext (fun _ => he _ _)⟩
    exact Fintype.sum_bijective b (((atPoint_bijective Sheeted.covering _
      (vertex 0)).of_comp_iff' b).mp (fiber_bijective f u he ht _)) _ _ fun _ => rfl

end Sheeted

/-- The two transfer identities in the torsor case. -/
theorem exists_torsor (A : Type) [AddCommGroup A] {ι : Type*} [Fintype ι]
    (hf : IsCoveringMap f) (hs : Function.Surjective f)
    (u : ι → C(X, X)) (he : ∀ i x, f (u i x) = f x)
    (ht : ∀ x z, f x = f z → ∃! i, u i x = z) :
    ∃ t : cochain A X ⟶ₖ cochain A Y,
      t.comp (pull A f) = Fintype.card ι • Cx.Hom.id _ ∧
      (pull A f).comp t = ∑ i, pull A (u i) := by
  have hd (y : Y) : Nonempty ({x // f x = y} ≃ Fin (Fintype.card ι)) := by
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨(Equiv.ofBijective _ (fiber_bijective f u he ht x)).symm.trans
      (Fintype.equivFin ι)⟩
  have : Sheeted f := ⟨hf, fun y => Finite.of_injective _ (hd y).some.injective⟩
  exact ⟨tr f, tr_pull f _ hd, pull_tr f u he ht⟩

end OAI.NumberTheory.Transcendence.Betti.Transfer
