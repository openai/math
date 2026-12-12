module

public import OAI.NumberTheory.Transcendence.Lefschetz.Space
public import OAI.NumberTheory.Transcendence.Lefschetz.TopCart

/-! # Squares from base change of spaces

If needed consider
```
attribute [local implicit_reducible] SpaceOver.forget SpaceOver.onSet SpaceOver.fiber SpaceOver.probe
```
for unification.
-/

@[expose] public section

open CategoryTheory Function Topology Set

namespace OAI.NumberTheory.Transcendence.Betti.SpaceOver

attribute [local implicit_reducible] forget onSet fiber probe

variable {B S T : Type} [TopologicalSpace B] [TopologicalSpace S] [TopologicalSpace T]
    (X : SpaceOver B) {Y : SpaceOver B} {u v : Set B}

def onSetπ (u : Set B) : C((onSet u).obj X, u) :=
  ⟨fun x ↦ ⟨X.π x.val, x.property⟩,
    (X.π.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma topCart_onSetVal (u : Set B) :
    TopCart ((onSetVal u).app X) (X.onSetπ u) X.π Subtype.val :=
  TopCart.subtype X.π.continuous u

lemma topCart_onSetMap (h : u ⊆ v) :
    TopCart ((onSetMap h).app X) (X.onSetπ u) (X.onSetπ v) (inclusion h) := by
  refine TopCart.of_right ?_ (topCart_onSetVal X v)
    (continuous_inclusion h) (fun _ ↦ rfl)
  exact topCart_onSetVal X u

lemma topCart_onSet_map {X} (f : X ⟶ Y) (u : Set B) :
    TopCart ((onSet u).map f) ((onSetVal u).app X) ((onSetVal u).app Y) f.hom := by
  refine TopCart.of_right ?_ (topCart_onSetVal Y u).flip
    f.hom.continuous (fun _ ↦ rfl)
  have eq : Y.onSetπ u ∘ ((onSet u).map f) = ⇑(X.onSetπ u) :=
    funext fun _ ↦ Subtype.ext (f.over _)
  rw [eq, show Y.π ∘ f.hom = ⇑X.π from funext f.over]
  exact (topCart_onSetVal X u).flip

lemma isEmbedding_onSetVal (u : Set B) : IsEmbedding ((onSetVal u).app X) :=
  .subtypeVal

lemma range_onSetVal (u : Set B) :
    range ((onSetVal u).app X) = X.π ⁻¹' u := by
  simp only [(X.topCart_onSetVal u).range_f, Subtype.range_val]

lemma isEmbedding_onSetMap (h : u ⊆ v) : IsEmbedding ((onSetMap h).app X) :=
  (X.topCart_onSetMap h).isEmbedding_f (.inclusion h)

lemma range_onSetMap (h : u ⊆ v) :
    range ((onSetMap h).app X) = (fun x ↦ X.π x.val) ⁻¹' u := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact y.property
  · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩

lemma isHomeomorph_onSetVal (h : range X.π ⊆ u) :
    IsHomeomorph ((onSetVal u).app X) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨X.isEmbedding_onSetVal u, fun x ↦ ⟨⟨x, h ⟨x, rfl⟩⟩, rfl⟩⟩

instance : IsIso (onSetVal (univ : Set B)) := by
  let (Y : SpaceOver B) : IsIso ((onSetVal univ).app Y) :=
    (TopCat.isIso_iff_isHomeomorph _).mpr (Y.isHomeomorph_onSetVal (subset_univ _))
  exact NatIso.isIso_of_isIso_app _

def probeπ (e : C(S, B)) : C((probe e).obj X, S) := ((baseChange e).obj X).π

lemma topCart_probeFst (e : C(S, B)) :
    TopCart ((probeFst e).app X) (X.probeπ e) X.π e :=
  TopCart.pullback X.π.continuous e.continuous

lemma topCart_probeMap (e : C(S, B)) (e' : C(T, B)) (f : C(S, T)) (hf) :
    TopCart ((probeMap e e' f hf).app X) (X.probeπ e) (X.probeπ e') f := by
  refine TopCart.of_right ?_ (X.topCart_probeFst e') f.continuous (fun _ ↦ rfl)
  rw [show e' ∘ f = ⇑e from funext hf]
  exact X.topCart_probeFst e

lemma topCart_probe_map {X} (f : X ⟶ Y) (e : C(S, B)) :
    TopCart ((probe e).map f) ((probeFst e).app X) ((probeFst e).app Y) f.hom := by
  refine TopCart.of_right ?_ (topCart_probeFst Y e).flip f.hom.continuous (fun _ ↦ rfl)
  rw [show Y.π ∘ f.hom = ⇑X.π from funext f.over]
  exact (topCart_probeFst X e).flip

lemma topCart_probeOnSet (e : C(S, B)) (h : ∀ s, e s ∈ u) :
    TopCart ((probeOnSet e h).app X) (X.probeπ e) (X.onSetπ u)
      (fun s ↦ (⟨e s, h s⟩ : u)) := by
  refine TopCart.of_right ?_ (X.topCart_onSetVal u) (e.continuous.subtype_mk _)
    (fun x ↦ Subtype.ext x.property)
  exact X.topCart_probeFst e

lemma topCart_fiberVal (b : B) :
    TopCart ((fiberVal b).app X) (fun _ ↦ ()) X.π (fun _ : Unit ↦ b) := by
  refine TopCart.of_isEmbedding .subtypeVal (.of_subsingleton _) X.π.continuous
    (fun x ↦ x.property) ?_
  rintro x ⟨_, h⟩; exact ⟨⟨x, h.symm⟩, rfl⟩

lemma topCart_fiber_map {X} (f : X ⟶ Y) (b : B) :
    TopCart ((fiber b).map f) ((fiberVal b).app X) ((fiberVal b).app Y) f.hom :=
  topCart_onSet_map f {b}

lemma topCart_ev (e : C(S, B)) (s : S) {b : B} (h : e s = b) :
    TopCart ((ev e s h).app X) (fun _ ↦ ()) (X.probeπ e) (fun _ : Unit ↦ s) := by
  subst b
  refine TopCart.of_right ?_ (X.topCart_probeFst e) continuous_const (fun _ ↦ rfl)
  exact X.topCart_fiberVal _

end OAI.NumberTheory.Transcendence.Betti.SpaceOver
