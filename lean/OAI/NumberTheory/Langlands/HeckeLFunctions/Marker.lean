module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dvs
public import Mathlib.Topology.Sets.Compacts

/-!
# Markers as a finite index type

A profile on a power can be decomposed as a sum indexed by its markers.
-/

@[expose] public section

noncomputable section

open CompactlySupported TopologicalSpace

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

variable {X : Type} [TopologicalSpace X] {U : Set X}

instance : IsOrderedModule ℝ C_c(X, ℝ) where
  smul_le_smul_of_nonneg_left _ ha _ _ h x := mul_le_mul_of_nonneg_left (h x) ha
  smul_le_smul_of_nonneg_right _ h _ _ ha x := mul_le_mul_of_nonneg_right ha (h x)

@[simp] lemma ccon_coe_abs (f : CcOn U) :
    (↑|f| : C_c(X, ℝ)) = |(f : C_c(X, ℝ))| := rfl

lemma ccon_tsupport (f : CcOn U) :
    tsupport (f : C_c(X, ℝ)) ⊆ U := f.2

/-- Consider an unconstrained compactly supported function as an element of `CcOn`. -/
def ccFull (X : Type) [TopologicalSpace X] :
    C_c(X, ℝ) →ₗ[ℝ] CcOn (Set.univ : Set X) :=
  LinearMap.id.codRestrict _ (fun _ => Set.subset_univ _)

/-- Compact subsets of `U`. -/
abbrev CompactsOn (U : Set X) :=
  {s : Compacts X // (s : Set X) ⊆ U}


instance : SemilatticeSup (CompactsOn U) :=
  Subtype.semilatticeSup (fun _ _ => Set.union_subset)

instance : OrderBot (CompactsOn U) :=
  Subtype.orderBot (Set.empty_subset _)

/-- Topological support as a compact. -/
def ccSupport (f : C_c(X, ℝ)) : Compacts X :=
  ⟨tsupport f, f.hasCompactSupport⟩

/-- Topological support as a compact in `U`. -/
def ccSupportOn (f : CcOn U) : CompactsOn U :=
  ⟨ccSupport f.val, f.2⟩

namespace Permission

variable {Z : Type} [TopologicalSpace Z]

/-- Unary leg or pair of legs. -/
inductive Marker (P : Permission Z) where
  | unary (i : Fin P.n)
  | graph (p : PairIdx P.n)
  deriving DecidableEq

variable {P : Permission Z}

namespace Marker

/-- Enumeration via a disjoint union. -/
def enum (P : Permission Z) : (Fin P.n ⊕ PairIdx P.n) ≃ P.Marker where
  toFun := Sum.elim unary graph
  invFun
    | unary i => .inl i
    | graph p => .inr p
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype P.Marker := Fintype.ofEquiv _ (enum P)

lemma sum_marker {A : Type*} [AddCommMonoid A] (f : P.Marker → A) :
    (∑ i, f i) = (∑ i, f (.unary i)) + ∑ p, f (.graph p) := by
  rw [← (enum P).sum_comp, Fintype.sum_sum_type]
  rfl


/-- Marker space (place points or poses). -/
abbrev Space (m : P.Marker) (Y : Type) : Type :=
  match m with
  | unary _ => Y
  | graph _ => Z

@[reducible] instance spaceTopology (m : P.Marker) (Y : Type) [TopologicalSpace Y] :
    TopologicalSpace (m.Space Y) :=
  match m with
  | unary _ => inferInstanceAs (TopologicalSpace Y)
  | graph _ => inferInstanceAs (TopologicalSpace Z)

/-- Permitted region. -/
abbrev region (m : P.Marker) (Y : Type) : Set (m.Space Y) :=
  match m with
  | unary _ => Set.univ
  | graph p => P.perm p

variable (m : P.Marker) (Y : Type) [TopologicalSpace Y]

lemma open_region : IsOpen (m.region Y) := by
  cases m with
  | unary _ => exact isOpen_univ
  | graph p => exact P.isOpen p

/-- The profile space indexed by one marker. -/
abbrev Part := CcOn (m.region Y)

/-- Possible supports indexed by one marker. -/
abbrev Support := CompactsOn (m.region Y)

/-- Component inclusion. -/
def incl : m.Part Y →ₗ[ℝ] P.Dvs Y :=
  match m with
  | unary i => (P.unary Y i).comp (CcOn Set.univ).subtype
  | graph p => P.graph Y p

/-- Component projection. -/
def proj : P.Dvs Y →ₗ[ℝ] m.Part Y :=
  match m with
  | unary i => (ccFull Y).comp <| (LinearMap.proj i).comp (LinearMap.fst ..)
  | graph p => (LinearMap.proj p).comp (LinearMap.snd ..)

lemma unary_incl (i : Fin P.n) (f) :
    (unary (P := P) i).incl Y f = P.unary Y i f.val := rfl

lemma graph_incl (p : PairIdx P.n) (f) :
    (graph (P := P) p).incl Y f = P.graph Y p f := rfl

lemma unary_proj (i : Fin P.n) (p) :
    (unary (P := P) i).proj Y p = ccFull Y (p.1 i) := rfl

lemma unary_proj_coe (i : Fin P.n) (p) :
    ((unary (P := P) i).proj Y p).val = p.1 i := rfl

lemma graph_proj (q : PairIdx P.n) (p) :
    (graph (P := P) q).proj Y p = p.2 q := rfl

@[simp] lemma proj_incl (f) : m.proj Y (m.incl Y f) = f := by
  cases m with
  | unary i =>
    apply Subtype.ext
    rw [unary_proj_coe, unary_incl, unary_fst, Pi.single_eq_same]
  | graph p =>
    rw [graph_proj, graph_incl, graph_snd, Pi.single_eq_same]

variable {m Y}

lemma proj_incl_of_ne {m' : P.Marker} (hne : m' ≠ m) (f) :
    m'.proj Y (m.incl Y f) = 0 := by
  cases m' <;> cases m
  · rw [unary_proj, unary_incl, unary_fst, Pi.single_eq_of_ne
      (ne_of_apply_ne _ hne), map_zero]
  · rw [unary_proj, graph_incl, graph_fst, Pi.zero_apply, map_zero]
  · rw [graph_proj, unary_incl, unary_snd]; rfl
  · rw [graph_proj, graph_incl, graph_snd,
      Pi.single_eq_of_ne (ne_of_apply_ne _ hne)]

lemma sum_incl_proj (p : P.Dvs Y) :
    (∑ i : P.Marker, i.incl Y (i.proj Y p)) = p := by
  rw [sum_marker]
  exact sum_unary_graph p

lemma proj_ext {p q : P.Dvs Y}
    (h : ∀ i : P.Marker, i.proj Y p = i.proj Y q) : p = q := by
  rw [← sum_incl_proj p, ← sum_incl_proj q]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (h i)

lemma le_iff {p q : P.Dvs Y} :
    p ≤ q ↔ ∀ i : P.Marker, i.proj Y p ≤ i.proj Y q := by
  constructor
  · rintro h (i | p)
    · exact h.1 i
    · exact h.2 p
  · exact fun h => ⟨fun i => h (.unary i), fun p => h (.graph p)⟩

variable (m Y)

lemma proj_mono : Monotone (m.proj Y) :=
  fun _ _ h => le_iff.mp h _

lemma proj_abs (p) : m.proj Y |p| = |m.proj Y p| := by
  cases m <;> rfl

lemma incl_le_incl {f g} : m.incl Y f ≤ m.incl Y g ↔ f ≤ g := by
  rw [le_iff]
  constructor
  · intro h
    simpa only [proj_incl] using h m
  · intro h i
    obtain rfl | ne := eq_or_ne i m
    · simpa only [proj_incl]
    · rw [proj_incl_of_ne ne, proj_incl_of_ne ne]

lemma incl_mono : Monotone (m.incl Y) :=
  fun _ _ => (incl_le_incl _ _).mpr

lemma incl_abs (f) : m.incl Y |f| = |m.incl Y f| := by
  apply proj_ext
  intro i
  rw [proj_abs]
  obtain rfl | ne := eq_or_ne i m
  · rw [proj_incl, proj_incl]
  · rw [proj_incl_of_ne ne, proj_incl_of_ne ne, abs_zero]

instance [T2Space Y] [T2Space Z] : T2Space (m.Space Y) := by
  cases m
  · exact inferInstanceAs (T2Space Y)
  · exact inferInstanceAs (T2Space Z)

instance [LocallyCompactSpace Y] [LocallyCompactSpace Z] :
    LocallyCompactSpace (m.Space Y) := by
  cases m
  · exact inferInstanceAs (LocallyCompactSpace Y)
  · exact inferInstanceAs (LocallyCompactSpace Z)

end Marker

/-- Tuple of supports. -/
abbrev Support (P : Permission Z) (Y : Type) [TopologicalSpace Y] :=
  (i : P.Marker) → i.Support Y

end Permission

end OAI.NumberTheory.Langlands.HeckeLFunctions
