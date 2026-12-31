module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Ops

/-!
# Movements (folds)

Folds can transport *all* operators. A refinement law packages
compatibility with row placements (leading to chart comparisons over
the underlying stack). We formulate packing and return in terms of folds.
See fc:stack:packing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open scoped Classical Cardinal

variable {k W : Type} [CommRing k] {P : Pool W} {M : Type} {m : M → Model k P}

structure Fold (B : Stage m) where
  row : P.I → P.I
  atModel : ∀ a : M, (m a).R →ₐ[k] (m a).R
  inj : ∀ a, Function.Injective (atModel a)
  supp {a s x} : x ∈ (m a).onWord s → atModel a x ∈ (m a).onWord (s.image row)
  obs {s x} : B.Obs s x → B.Obs (s.image row) (fun a => atModel a (x a))
  refine (p : B.Rows) : ∃ q r : B.Rows, ∀ a x,
    atModel a ((m a).move (B.rowMove (p*q)) x) = (m a).move (B.rowMove r) x

variable {B : Stage m}

namespace Fold

variable (f : B.Fold)

def total : Families m →ₐ[k] Families m :=
  AlgHom.pi fun a => (f.atModel a).comp (Pi.evalAlgHom k _ a)

@[simp] theorem total_apply (x : Families m) (a) : f.total x a = f.atModel a (x a) := rfl

theorem total_injective : Function.Injective f.total :=
  fun _ _ h => funext fun _ => f.inj _ (congrFun h _)

theorem obs_total {s x} (h : B.Obs s x) : B.Obs (s.image f.row) (f.total x) := f.obs h

def map : B.Chart →ₐ[k] B.Chart :=
  (f.total.comp B.values).codRestrict B.chartAlg fun x =>
    (x.cover).elim fun _ h => ⟨_, f.obs_total h⟩

@[simp] theorem values_map (x : B.Chart) :
    B.values (f.map x) = f.total (B.values x) := rfl

@[simp] theorem read_map (x : B.Chart) (a) :
    B.read a (f.map x) = f.atModel a (B.read a x) := rfl

theorem map_mem {s x} (h : x ∈ B.word s) : f.map x ∈ B.word (s.image f.row) :=
  f.obs_total h

theorem map_injective : Function.Injective f.map :=
  fun _ _ h => B.values_injective (f.total_injective (congrArg B.values h))

theorem compare : ∃ q r : B.Rows, ∀ x, f.map (B.rowMap q x) = B.rowMap r x := by
  obtain ⟨q,r,h⟩ := f.refine 1
  exact ⟨_,_, fun _ => Chart.ext fun _ => h _ _⟩

/-- Fold is the identity here. -/
structure Fixes (J : Set P.I) : Prop where
  row : ∀ i ∈ J, f.row i = i
  fixed {a s x} : ↑s ⊆ J → x ∈ (m a).onWord s → f.atModel a x = x

/-- Carries word-safety in a given state. -/
def Carries (A : B.State) : Prop :=
  ∀ ⦃s x⦄, x ∈ A.alg → B.Safe s x → B.Safe (s.image f.row) (f.total x)


/-- Carries word-safety (without limiting to a state). -/
def CarriesAll : Prop :=
  ∀ ⦃s x⦄, B.Safe s x → B.Safe (s.image f.row) (f.total x)

/-- Returns a state's elements supported on I to observables. -/
def Returns (A : B.State) (I : Set P.I) : Prop :=
  ∀ ⦃s x⦄, x ∈ A.alg → B.Safe s x → ↑s ⊆ I → B.Obs (s.image f.row) (f.total x)

/-- Merges rows I onto one row avoiding J. In particular the fold
fixes a full column containing J. -/
structure Merge (I J : Set P.I) (i : P.I) : Prop where
  row : ∀ k ∈ I, f.row k = i
  fresh : i ∉ I ∪ J
  outside : ∀ k, k ∉ I → f.row k ≠ i
  injective : Set.InjOn f.row Iᶜ
  fixes : f.Fixes J
  column : ∃ p : B.Rows, (∀ k ∈ J, p k = k) ∧ f.Fixes (Set.range p)

end Fold

/-- Packing and return property, using folds with a given property. -/
structure Merges (B : Stage m) (ok : B.Fold → Prop) : Prop where
  pack (I J : Set P.I) : #I ≤ 𝔠 → #J < P.κ → Disjoint I J →
    ∃ f i, ok f ∧ f.Merge I J i ∧ f.CarriesAll
  return_ (A : B.State) (I J : Set P.I) : #I ≤ 𝔠 → #J < P.κ → Disjoint I J →
    ∃ f i, ok f ∧ f.Merge I J i ∧ f.Carries A ∧ f.Returns A I

