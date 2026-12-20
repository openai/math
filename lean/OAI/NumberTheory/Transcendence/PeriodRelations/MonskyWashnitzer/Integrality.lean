module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakRing
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integrality and weak completeness

* Changing coefficients in a bounded set does not affect weak completeness.
* For an integral extension, digits of linear growth over coefficients
  from the base can be expanded in finitely many elements, with digits
  of linear growth in the base.
* Thus any p-separated integral extension of a weakly complete ring
  is weakly complete with the same coefficients. (Not claiming separation
  is automatic.)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    {S : Subring A} {T : Subring B}

/-- A set is bounded relative to S if it lies in a fixed finite S-module. -/
def SBounded (S : Subring A) (t : Set A) : Prop :=
  ∃ s : Set A, s.Finite ∧ ∀ a ∈ t, Deg S s 1 a

lemma Deg.mem_subring {a : A} {s : Set A} {n : ℕ} (h : Deg S s n a)
    {T : Subring A} (hS : S ≤ T) (hs : s ⊆ T) : a ∈ T := by
  induction h with
  | const hx => exact hS hx
  | step hx _ ih => exact mul_mem (hs hx) ih
  | add _ _ ih jh => exact add_mem ih jh

namespace SBounded

variable {u v : Set A}

lemma mono (h : SBounded S u) (e : v ⊆ u) : SBounded S v := by
  obtain ⟨s,f,a⟩ := h
  exact ⟨_,f,fun _ hx => a _ (e hx)⟩

lemma of_le {R : Subring A} (e : R ≤ S) : SBounded S R :=
  ⟨_, Set.finite_empty, fun _ hx => .const (e hx)⟩

lemma finite (hu : u.Finite) : SBounded S u :=
  ⟨u, hu, fun _ hx => .var hx⟩

lemma image (h : SBounded S u) (f : A →+* B) (hc : S ≤ T.comap f) :
    SBounded T (f '' u) := by
  obtain ⟨s,fs,a⟩ := h
  refine ⟨_, fs.image f, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (a _ hx).map _ hc (fun _ hx => ⟨_,hx,rfl⟩)

lemma of_finite (f : A →+* B) (hf : f.Finite) :
    SBounded f.range Set.univ := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨n,g,h⟩ := Module.Finite.exists_fin (R := A) (M := B)
  refine ⟨_, Set.finite_range g, fun x _ => ?_⟩
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A (v := g) (x := x)).mp (h.ge trivial)
  exact Deg.sum fun i _ => (Deg.var (Set.mem_range_self i)).const_mul ⟨_,rfl⟩

lemma range (f : A →+* B) (g : B →+* C) {U : Subring C} (hf : f.Finite)
    (h : ∀ a, g (f a) ∈ U) : SBounded U g.range :=
  ((of_finite f hf).image g (by rintro _ ⟨x,rfl⟩; exact h x)).mono
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,trivial,rfl⟩)

lemma family {I : Type*} [Finite I] {u : I → Set A} (h : ∀ i, SBounded S (u i)) :
    ∃ s : Set A, s.Finite ∧ ∀ i, ∀ a ∈ u i, Deg S s 1 a := by
  choose s fs hs using h
  exact ⟨_, Set.finite_iUnion fs, fun i _ hx =>
    (hs i _ hx).subset (Set.subset_iUnion _ i)⟩

lemma growth (h : SBounded S u) {x : ℕ → A} (hx : ∀ n, x n ∈ u) :
    Growth S x := by
  obtain ⟨s,fs,g⟩ := h
  exact ⟨_,fs,fun n => (g _ (hx n)).mono (Nat.succ_pos n)⟩

end SBounded

lemma Growth.map_bounded {x : ℕ → A} (hx : Growth S x) (f : A →+* B)
    (h : SBounded T (S.map f)) :
    Growth T (fun n => f (x n)) := by
  obtain ⟨s,fs,g⟩ := hx
  obtain ⟨t,ft,h⟩ := h
  apply of_deg ((fs.image f).union ft) 2

  intro n
  exact ((g n).subst' f (fun _ ha => (h _ ⟨_,ha,rfl⟩).subset Set.subset_union_right)
    (fun _ ha => .var (Or.inl (Set.mem_image_of_mem f ha)))).mono (by omega)

lemma Growth.of_bounded {T : Subring A} {x : ℕ → A} (hx : Growth T x)
    (h : SBounded S T) : Growth S x :=
  hx.map_bounded (.id _) (by rwa [Subring.map_id])

lemma WeaklyComplete.bounded {p : ℕ} {T : Subring A} (h : WeaklyComplete p S)
    (e : SBounded S T) : WeaklyComplete p T :=
  ⟨h.hausdorff, fun hx => h.exists_sum (hx.of_bounded e)⟩

/-! ## Expanding in an integral extension -/

section

variable (f : A →+* B) {s : Set B}

/-- Choose finitely many elements to expand the growing digits in,
with multiplication by each of the variables realized by a matrix. -/
lemma integral_generators (hf : f.IsIntegral) (hs : s.Finite) :
    ∃ (k : ℕ) (g : Fin k → B),
      (∃ a : Fin k → A, ∑ i, f (a i) * g i = 1) ∧
      ∀ x : s, ∀ j, ∃ a : Fin k → A, ∑ i, f (a i) * g i = (x:B) * g j := by
  let := f.toAlgebra
  let R := Algebra.adjoin A s
  have : Module.Finite A R :=
    Algebra.finite_adjoin_of_finite_of_isIntegral hs fun x _ => hf x
  obtain ⟨k,e,h⟩ := Module.Finite.exists_fin (R := A) (M := R)

  have gen (x : R) : ∃ a : Fin k → A, ∑ i, f (a i) * (e i : B) = (x : B) := by
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun A (v := e) (x := x)).mp (h.ge trivial)
    refine ⟨a, ?_⟩
    change (∑ i, R.val (a i • e i)) = R.val x
    rw [← map_sum, ha]
  exact ⟨k, _, gen 1, fun x j => gen (⟨x,Algebra.subset_adjoin x.property⟩ * e j)⟩

lemma integral_expand_deg (S : Subring A) (hf : f.IsIntegral) (hs : s.Finite) :
    ∃ (k : ℕ) (g : Fin k → B) (t : Set A), t.Finite ∧
      ∀ (n : ℕ) (x : B), Deg (S.map f) s n x →
        ∃ a : Fin k → A, (∀ i, Deg S t (n+1) (a i)) ∧
          ∑ i, f (a i) * g i = x := by
  obtain ⟨k,g,⟨v,hv⟩,h⟩ := integral_generators f hf hs
  choose M hm using h
  let t : Set A := Set.range v ∪ ⋃ x, ⋃ i, Set.range (M x i)
  have : Finite s := hs.to_subtype
  refine ⟨k, g, t, (Set.finite_range _).union
    (Set.finite_iUnion (fun _ => Set.finite_iUnion fun _ => Set.finite_range _)), ?_⟩
  intro n x hx
  induction hx with
  | const hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    refine ⟨fun i => a * v i, fun i =>
      ((Deg.var (s := t) (Or.inl ⟨_,rfl⟩)).const_mul ha).mono (Nat.succ_pos _), ?_⟩
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, hv, mul_one]
  | add _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨fun i => a i + b i, fun i => .add (ha i) (hb i),
      by simp only [map_add, add_mul, Finset.sum_add_distrib, ea, eb]⟩
  | @step n x y hx _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    let z : s := ⟨x,hx⟩
    have mem (j i) : M z j i ∈ t := Or.inr (Set.mem_iUnion.mpr
      ⟨z,Set.mem_iUnion.mpr ⟨j,i,rfl⟩⟩)
    refine ⟨fun i => ∑ j, a j * M z j i,
      fun i => .sum fun j _ => (ha j).mul (.var (mem j i)), ?_⟩
    simp only [map_sum, Finset.sum_mul, map_mul, mul_assoc]
    rw [Finset.sum_comm, ← ea, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hm]
    exact mul_left_comm _ x _

lemma Growth.expand_integral (hf : f.IsIntegral)
    {x : ℕ → B} (hx : Growth (S.map f) x) :
    ∃ (k : ℕ) (g : Fin k → B) (w : Fin k → ℕ → A),
      (∀ i, Growth S (w i)) ∧
      ∀ n, ∑ i, f (w i n) * g i = x n := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨k,g,t,ht,h⟩ := integral_expand_deg f S hf hs
  choose a ha ea using fun n => h _ _ (hx n)
  exact ⟨k,g,fun i n => a n i, fun i => Growth.of_deg ht 2
    (fun n => (ha n i).mono (by omega)),ea⟩

end

variable {p : ℕ}

lemma HasDigits.zero : HasDigits p (fun _ => 0) (0:A) := by
  intro n
  simp [Digits.read, Digits.cut]

lemma HasDigits.sum {I : Type*} {s : Finset I} {x : I → ℕ → A} {a : I → A}
    (h : ∀ i ∈ s, HasDigits p (x i) (a i)) :
    HasDigits p (fun n => ∑ i ∈ s, x i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (HasDigits.zero (p := p) (A := A))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun _ hj =>
      h _ (Finset.mem_insert_of_mem hj)))

lemma HasDigits.mul_right {x : ℕ → A} {a : A} (h : HasDigits p x a) (b : A) :
    HasDigits p (fun n => x n * b) (a * b) :=
  h.map (AddMonoidHom.mulRight b)

lemma WeaklyComplete.of_integral (h : WeaklyComplete p S)
    (f : A →+* B) (hf : f.IsIntegral)
    (sep : IsHausdorff (powerIdeal p B) B) :
    WeaklyComplete p (S.map f) := by
  refine ⟨sep, ?_⟩
  intro x hx
  obtain ⟨k,g,w,hw,eq⟩ := hx.expand_integral f hf
  choose a ha using fun i => h.exists_sum (hw i)
  exact ⟨∑ i, f (a i) * g i, (funext eq) ▸ HasDigits.sum
    (fun i _ => ((ha i).map f).mul_right (g i))⟩

lemma Growth.uniform {I : Type*} [Finite I] {x : I → ℕ → A}
    (h : ∀ i, Growth S (x i)) :
    ∃ s : Set A, s.Finite ∧ ∀ i n, Deg S s (n+1) (x i n) := by
  choose s fs hs using h
  exact ⟨_, Set.finite_iUnion fs, fun i n => (hs i n).subset (Set.subset_iUnion _ i)⟩

lemma SBounded.exists_subring (hint : S.subtype.IsIntegral)
    {u : Set A} (h : SBounded S u) :
    ∃ T : Subring A, S ≤ T ∧ u ⊆ T ∧ SBounded S T := by
  obtain ⟨s,fs,h⟩ := h
  let T := Algebra.adjoin S s
  have le : S ≤ T.toSubring := fun x hx => T.algebraMap_mem ⟨x,hx⟩
  refine ⟨T.toSubring, le, fun x hx =>
    (h _ hx).mem_subring le (Algebra.subset_adjoin (R := S)), ?_⟩
  have : Module.Finite S T :=
    Algebra.finite_adjoin_of_finite_of_isIntegral fs (fun x _ => hint x)
  exact (SBounded.range (algebraMap S T) T.val.toRingHom (U := S)
    (RingHom.finite_algebraMap.mpr this) (fun x => x.property)).mono
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)

/-! ## Specified generators -/

lemma deg_of_mem_adjoin [Algebra A B] {t : Set B} {x : B}
    (hx : x ∈ Algebra.adjoin A t) :
    ∃ n, Deg (algebraMap A B).range t n x := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h => exact ⟨_,.var h⟩
  | algebraMap => exact ⟨0,.const ⟨_,rfl⟩⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    exact ⟨max m n,.add (hm.mono (le_max_left ..)) (hn.mono (le_max_right ..))⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    exact ⟨m+n,.mul hm hn⟩

lemma Deg.finite_coeff (f : A →+* B) {t : Set B} {n} {x}
    (h : Deg f.range t n x) :
    ∃ s : Set A, s.Finite ∧ ∀ U : Subring A, s ⊆ U → Deg (U.map f) t n x := by
  induction h with
  | const hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨_,Set.finite_singleton a,fun _ e => .const ⟨_,e rfl,rfl⟩⟩
  | step hx _ ih =>
    obtain ⟨s,fs,hs⟩ := ih
    exact ⟨_,fs,fun _ e => .step hx (hs _ e)⟩
  | add _ _ ih jh =>
    obtain ⟨s,fs,hs⟩ := ih
    obtain ⟨t,ft,ht⟩ := jh
    exact ⟨_,fs.union ft,fun _ e =>
      .add (hs _ (Set.subset_union_left.trans e)) (ht _ (Set.subset_union_right.trans e))⟩

lemma deg_of_mem_adjoin_family [Algebra A B] {t : Set B}
    {u : Set B} (fu : u.Finite) (h : u ⊆ Algebra.adjoin A t) :
    ∃ k, ∃ s : Set A, s.Finite ∧ ∀ U : Subring A, s ⊆ U →
      ∀ x ∈ u, Deg (U.map (algebraMap A B)) t k x := by
  choose n hn using fun x : u => deg_of_mem_adjoin (h x.property)
  choose s fs hs using fun x => (hn x).finite_coeff _
  have : Finite u := fu.to_subtype
  obtain ⟨k,hk⟩ := (Set.finite_range n).bddAbove
  exact ⟨k,_, Set.finite_iUnion fs, fun _ e x hx =>
    (hs ⟨x,hx⟩ _ ((Set.subset_iUnion s _).trans e)).mono (hk (Set.mem_range_self _))⟩

lemma Growth.rebase [Algebra A B] {t : Set B} (ht : Algebra.adjoin A t = ⊤)
    {I : Type*} [Finite I] {x : I → ℕ → B}
    (hx : ∀ i, Growth (S.map (algebraMap A B)) (x i)) :
    ∃ k, ∃ s : Set A, s.Finite ∧ ∀ U : Subring A, S ≤ U → s ⊆ U →
      ∀ i n, Deg (U.map (algebraMap A B)) t (k*(n+1)) (x i n) := by
  obtain ⟨u,fu,hu⟩ := Growth.uniform hx
  obtain ⟨k,s,fs,hs⟩ := deg_of_mem_adjoin_family (A := A) (t := t) fu
    (by rw [ht]; exact fun _ _ => trivial)
  exact ⟨k,s,fs, fun _ h e i n =>
    ((hu i n).enlarge (by rintro _ ⟨a,ha,rfl⟩; exact ⟨a,h ha,rfl⟩)).subst (hs _ e)⟩

lemma Growth.rebase_range [Algebra A B] {t : Set B} (ht : Algebra.adjoin A t = ⊤)
    {x : ℕ → B} (hx : Growth (algebraMap A B).range x) :
    ∃ k, ∀ n, Deg (algebraMap A B).range t (k*(n+1)) (x n) := by
  rw [RingHom.range_eq_map] at hx ⊢
  obtain ⟨k,_,_,h⟩ := Growth.rebase ht (fun _ : Unit => hx)
  exact ⟨k,h ⊤ le_rfl (fun _ _ => trivial) ()⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
