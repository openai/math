module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model

/-!
# Larger commutative operator rings on the chart ("states")

Throughout, the unclustered or clustered *chart* itself, its tests and the resulting topos
are unchanged. We will also need auxiliary affine tests sitting **over** that chart:

* in P3, to test independence of cup products, via a column construction;
* in P2, for lifting fppf covers and taking restrictions to a positive-primitive subquotient.

To streamline bookkeeping, allow rings larger than observable rings. Keep background and
seed-commutation conditions on the operators, but replace the double commutant condition by a
commutativity condition on selected operators. We still require inclusion of the entire
observable ring. This is easy because the observables are central among operators meeting those
background and seed-commutation conditions.

Under packing hypotheses of P2, a small (at most continuum) set of extra generators can be
moved onto a single row, and taken as additional seeds. Thus such test data can be "returned"
to ordinary observables.

This file defines the state notion. No site hypotheses are needed here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
open scoped Classical

universe u

variable {k W : Type u} [CommRing k] {P : Pool W} {M : Type u} {m : M → Model k P}

variable (B : Stage m)

/-- The background and seed-commutation conditions. -/
structure Safe (s : Finset P.I) (x : Families m) : Prop where
  bg : x ∈ B.bg s
  goodAt (a : M) (i : P.I) : i ∈ s → (B.color i).GoodAt i a s (x a)

variable {B} {s t : Finset P.I} {x y : Families m}

theorem Obs.safe (h : B.Obs s x) : B.Safe s x :=
  ⟨h.bg, fun a i hi => (h.good a).seed i hi⟩

theorem Safe.supp (h : B.Safe s x) (a : M) : x a ∈ (m a).onWord s :=
  B.valid h.bg a

theorem Safe.good (h : B.Safe s x) (a : M) : B.Good s a s (x a) :=
  ⟨le_rfl, h.supp a, h.goodAt a⟩

theorem Safe.mono (h : B.Safe s x) (hst : s ⊆ t) : B.Safe t x := by
  refine ⟨B.mono hst h.bg, fun a i _ u z hz hu => ?_⟩
  by_cases hi : i ∈ s
  · exact h.goodAt a i hi u z hz fun j hj hj' => hu j hj (hst hj')
  · apply (m a).commute ((B.color i).valid hz).2.2 (h.supp a)
    rw [Finset.disjoint_left]
    intro j hj hj'
    obtain rfl := hu j hj (hst hj')
    contradiction

theorem Safe.add (h : B.Safe s x) (h' : B.Safe s y) : B.Safe s (x + y) :=
  ⟨(B.bg s).add_mem h.bg h'.bg, fun a i hi _ _ hz hu =>
    (h.goodAt a i hi _ _ hz hu).add_right (h'.goodAt a i hi _ _ hz hu)⟩

theorem Safe.mul (h : B.Safe s x) (h' : B.Safe s y) : B.Safe s (x * y) :=
  ⟨(B.bg s).mul_mem h.bg h'.bg, fun a i hi _ _ hz hu =>
    (h.goodAt a i hi _ _ hz hu).mul_right (h'.goodAt a i hi _ _ hz hu)⟩

theorem Safe.commute_of_disjoint (hx : B.Safe s x) (hy : B.Safe t y)
    (hst : Disjoint s t) : Commute x y := by
  apply funext
  intro a
  exact (m a).commute (hx.supp a) (hy.supp a) hst

theorem Obs.commute_of_safe (hx : B.Obs s x) (hy : B.Safe t y) : Commute x y := by
  apply funext
  intro a
  exact (hx.mono (t := s ∪ t) Finset.subset_union_left).accept a _ _
    ((hy.mono Finset.subset_union_right).good a)

variable (B)

/-- Subalgebra of operators safe on a particular word. -/
def envWord (s : Finset P.I) : Subalgebra k (Families m) where
  carrier := {x | B.Safe s x}
  add_mem' := Safe.add
  mul_mem' := Safe.mul
  algebraMap_mem' c := (B.obs_algebraMap s c).safe

theorem envWord_mono : Monotone B.envWord := fun _ _ h _ hx => Safe.mono hx h

/-- Subalgebra of operators safe on some word in the indicated positions. -/
def envOn (S : Set P.I) : Subalgebra k (Families m) where
  carrier := {x | ∃ s : Finset P.I, ↑s ⊆ S ∧ B.Safe s x}
  add_mem' := by
    rintro x y ⟨s, hS, hx⟩ ⟨t, hT, hy⟩
    exact ⟨s ∪ t, by simpa using Set.union_subset hS hT,
      (hx.mono Finset.subset_union_left).add (hy.mono Finset.subset_union_right)⟩
  mul_mem' := by
    rintro x y ⟨s, hS, hx⟩ ⟨t, hT, hy⟩
    exact ⟨s ∪ t, by simpa using Set.union_subset hS hT,
      (hx.mono Finset.subset_union_left).mul (hy.mono Finset.subset_union_right)⟩
  algebraMap_mem' c := ⟨∅, by simp, (B.obs_algebraMap _ c).safe⟩

theorem envOn_mono : Monotone B.envOn := by
  rintro _ _ h _ ⟨s, hs, hx⟩
  exact ⟨s, hs.trans h, hx⟩

theorem envOn_finset : B.envOn (s : Set P.I) = B.envWord s := by
  apply le_antisymm
  · rintro _ ⟨t, ht, hx⟩
    exact hx.mono ht
  · exact fun _ hx => ⟨_, Set.Subset.rfl, hx⟩

/-- Subalgebra of all safe operators. -/
abbrev env := B.envOn Set.univ

variable {B}

theorem mem_env_iff : x ∈ B.env ↔ ∃ s, B.Safe s x :=
  exists_congr fun _ => and_iff_right (Set.subset_univ _)

theorem Safe.mem_env (hx : B.Safe s x) : x ∈ B.env := mem_env_iff.mpr ⟨_, hx⟩

theorem chart_env_commute (hx : x ∈ B.chartAlg) (hy : y ∈ B.env) : Commute x y := by
  obtain ⟨s, hx⟩ := hx
  obtain ⟨t, hy⟩ := mem_env_iff.mp hy
  exact hx.commute_of_safe hy

variable (B)

/-- A commutative subalgebra of safe operators including the chart ring. -/
@[ext]
structure State where
  alg : Subalgebra k (Families m)
  commute : ∀ ⦃x y⦄, x ∈ alg → y ∈ alg → Commute x y
  safe : alg ≤ B.env
  chart : B.chartAlg ≤ alg

namespace State

variable {B} (A : B.State)

instance : PartialOrder B.State :=
  PartialOrder.lift alg fun _ _ h => State.ext h

instance : OrderBot B.State where
  bot := {
    alg := B.chartAlg
    commute := by
      rintro _ _ ⟨_, hx⟩ ⟨_, hy⟩
      exact hx.commute hy
    safe := by
      rintro _ ⟨_, hx⟩
      exact hx.safe.mem_env
    chart := le_rfl
  }
  bot_le A := A.chart

@[simp]
theorem alg_bot : (⊥ : B.State).alg = B.chartAlg := rfl

/-- The test ring. -/
def R : Type u := A.alg

instance : CommRing A.R where
  __ := (inferInstance : Ring A.alg)
  mul_comm x y := by
    change (_ * _ : A.alg) = _
    apply Subtype.ext
    exact A.commute x.2 y.2

instance : Algebra k A.R := (inferInstance : Algebra k A.alg)

/-- Interpret the test in all the models. -/
def values : A.R →ₐ[k] Families m := A.alg.val

theorem values_injective : Function.Injective A.values := Subtype.val_injective

/-- Structure map from the chart. -/
def incl : B.Chart →ₐ[k] A.R := Subalgebra.inclusion A.chart

@[simp]
theorem values_incl (x : B.Chart) : A.values (A.incl x) = B.values x := rfl

/-- The safe elements supported on a finite set of positions. -/
def word (s : Finset P.I) : Subalgebra k A.R := (B.envWord s).comap A.values

theorem mem_word (s) (x : A.R) : x ∈ A.word s ↔ B.Safe s (A.values x) := .rfl

theorem word_mono : Monotone A.word := fun _ _ h _ hx => B.envWord_mono h hx

theorem cover (x : A.R) : ∃ s, x ∈ A.word s := mem_env_iff.mp (A.safe x.2)

variable {A} {A' : B.State}

/-- Canonical inclusion of test rings. -/
def inclusion (h : A ≤ A') : A.R →ₐ[k] A'.R := Subalgebra.inclusion h

@[simp]
theorem values_inclusion (h : A ≤ A') (x : A.R) : A'.values (inclusion h x) = A.values x :=
  rfl

@[simp]
theorem inclusion_incl (h : A ≤ A') (x : B.Chart) :
    inclusion h (A.incl x) = A'.incl x := rfl

@[simp]
theorem inclusion_mem_word (h : A ≤ A') (x : A.R) :
    inclusion h x ∈ A'.word s ↔ x ∈ A.word s := .rfl

end State
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
