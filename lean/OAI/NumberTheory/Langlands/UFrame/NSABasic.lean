module

public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ultrafilter frames

`UFrame I` wraps an ultrafilter on `I`, providing common nonstandard analysis conventions.
We use *raw sequences* `x : ∀ i, X i` and assertions `∀ᶠ i in U.f, ...`: transfer then needs
no formal syntax and works with dependent types. Use inhabited fibers where possible, so that
existential witnesses may be chosen on the whole index set; see `U.eventually_exists`,
`U.eventually_forall` and `filter_upwards`.

See `OAI.NumberTheory.Langlands.UFrame.Germ` for optional ultraproduct quotients.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands

/-- Ultrafilter on an index set. -/
structure UFrame (I : Type*) where
  ultra : Ultrafilter I

namespace UFrame

variable {I : Type*} {J : Type*} {K : Type*} (U : UFrame I) (V : UFrame J)

/-- The underlying filter. -/
abbrev f : Filter I := U.ultra

include U in
lemma nonempty : Nonempty I := U.f.nonempty_of_neBot

/-- Countably incomplete. -/
class CI (U : UFrame I) : Prop where
  exists_tendsto (U) : ∃ g : I → ℕ, Tendsto g U.f atTop

/-- A pushforward map between ultrafilters. -/
structure Reindex (U : UFrame I) (V : UFrame J) where
  toFun : I → J
  tendsto' : Tendsto toFun U.f V.f

namespace Reindex

variable {U V} {W : UFrame K}

instance : CoeFun (U.Reindex V) (fun _ => I → J) := ⟨toFun⟩

lemma tendsto (r : U.Reindex V) : Tendsto r U.f V.f := r.tendsto'

lemma map_eq (r : U.Reindex V) : U.f.map r = V.f :=
  V.ultra.unique r.tendsto


lemma eventually_iff (r : U.Reindex V) {P : J → Prop} :
    (∀ᶠ i in U.f, P (r i)) ↔ ∀ᶠ j in V.f, P j := by rw [← r.map_eq]; rfl

lemma ci (r : U.Reindex V) [V.CI] : U.CI := by
  obtain ⟨g, hg⟩ := CI.exists_tendsto V
  exact ⟨g ∘ r, hg.comp r.tendsto⟩

@[ext]
lemma ext {r s : U.Reindex V} (h : ∀ i, r i = s i) : r = s := by
  cases r; cases s; congr; exact funext h

/-- Identity reindexing. -/
@[instance_reducible] protected def id (U : UFrame I) : U.Reindex U := ⟨fun i => i, tendsto_id⟩

@[simp] lemma id_apply (i : I) : Reindex.id U i = i := rfl

/-- Composite reindexing. -/
@[instance_reducible] def comp (s : V.Reindex W) (r : U.Reindex V) : U.Reindex W :=
  ⟨(fun i => s (r i)), s.tendsto.comp r.tendsto⟩

@[simp] lemma comp_apply (s : V.Reindex W) (r : U.Reindex V) (i : I) :
    s.comp r i = s (r i) := rfl

end Reindex

section Bind
variable {S : I → Type*} (T : ∀ i, UFrame (S i))

/-- The iterated ultrafilter on dependent pairs, outer quantifier `U`. -/
def bind : UFrame (Sigma S) :=
  ⟨U.ultra.bind fun i => (T i).ultra.map (Sigma.mk i)⟩

lemma eventually_bind {T : ∀ i, UFrame (S i)} {P : Sigma S → Prop} :
    (∀ᶠ ij in (U.bind T).f, P ij) ↔ ∀ᶠ i in U.f, ∀ᶠ j in (T i).f, P ⟨i, j⟩ := .rfl


/-- Projection to the outer index. -/
@[instance_reducible] def bindFst : (U.bind T).Reindex U :=
  ⟨Sigma.fst, fun _ hs => by
    apply (eventually_bind U).2
    filter_upwards [hs] with i hi
    exact Eventually.of_forall fun _ => hi⟩

instance ci_bind_left [U.CI] : (U.bind T).CI := (U.bindFst T).ci

instance ci_bind_right [∀ i, (T i).CI] : (U.bind T).CI := by
  choose g hg using fun i => CI.exists_tendsto (T i)
  refine ⟨fun ij => g ij.1 ij.2, fun _ hs => ?_⟩
  apply (eventually_bind U).2
  exact Eventually.of_forall fun i => hg i hs

end Bind

/-- The iterated ultrafilter on pairs, outer quantifier `U`. -/
def prod : UFrame (I × J) := ⟨U.ultra.bind fun i => V.ultra.map (Prod.mk i)⟩

lemma eventually_prod {V : UFrame J} {P : I × J → Prop} :
    (∀ᶠ ij in (U.prod V).f, P ij) ↔ ∀ᶠ i in U.f, ∀ᶠ j in V.f, P (i, j) := .rfl

/-- Projection to the first index. -/
@[instance_reducible] def prodFst : (U.prod V).Reindex U :=
  ⟨Prod.fst, fun _ hs => by
    apply (eventually_prod U).2
    filter_upwards [hs] with i hi
    exact Eventually.of_forall fun _ => hi⟩

/-- Projection to the second index. -/
@[instance_reducible] def prodSnd : (U.prod V).Reindex V :=
  ⟨Prod.snd, fun _ hs => (eventually_prod U).mpr (Eventually.of_forall fun _ => hs)⟩

instance ci_prod_left [U.CI] : (U.prod V).CI := (U.prodFst V).ci


instance ci_prod_right [V.CI] : (U.prod V).CI := (U.prodSnd V).ci

/-- A chosen free ultrafilter on ℕ. -/
noncomputable def omega : UFrame ℕ := ⟨Ultrafilter.of atTop⟩

lemma omega_le_atTop : omega.f ≤ atTop := Ultrafilter.of_le atTop

instance : omega.CI := ⟨id, tendsto_id'.mpr omega_le_atTop⟩

variable {X : I → Type*} [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop}

/-- Choose a witness sequence. -/
lemma eventually_exists :
    (∀ᶠ i in U.f, ∃ x, P i x) ↔ ∃ x : ∀ i, X i, ∀ᶠ i in U.f, P i (x i) := by
  constructor
  · intro h
    exact ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩
  · rintro ⟨x, h⟩
    exact h.mono fun _ hi => ⟨_, hi⟩

/-- Test a universal on all sequences. -/
lemma eventually_forall :
    (∀ᶠ i in U.f, ∀ x, P i x) ↔ ∀ x : ∀ i, X i, ∀ᶠ i in U.f, P i (x i) := by
  simpa only [← Ultrafilter.eventually_not, not_exists, not_not] using
    not_congr (U.eventually_exists (P := fun i x => ¬ P i x))

end UFrame
end OAI.NumberTheory.Langlands

