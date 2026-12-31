module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Support
public import Mathlib.RingTheory.FiniteType

/-!
# Principal-open maps and countable support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Ajar
open Set PrimeSpectrum

variable {R S : Type} [CommRing R] [CommRing S]


abbrev into (a : R) := algebraMap R (Localization.Away a)

theorem unit (a : R) : IsUnit (into a a) := IsLocalization.Away.algebraMap_isUnit a

variable {a : R} {b : S} {f : R →+* S}

abbrev lift (h : IsUnit (f a)) : Localization.Away a →+* S :=
  IsLocalization.Away.lift a h

theorem lift_into (h : IsUnit (f a)) (x) : lift h (into a x) = f x :=
  IsLocalization.Away.lift_eq _ _ _

def map (e : f a = b) : Localization.Away a →+* Localization.Away b :=
  lift (f := (into b).comp f) (by rw [RingHom.comp_apply,e]; exact unit b)

theorem map_into (e : f a = b) (x) :
    map e (into a x) = into b (f x) := by rw [map,lift_into]; rfl

theorem clear (x : Localization.Away a) :
    ∃ n : ℕ, ∃ y, x * into a a ^ n = into a y := IsLocalization.Away.surj ..

theorem map_inj (e : f a = b) (h : Function.Injective f) : Function.Injective (map e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x eq
  obtain ⟨n,y,k⟩ := clear x
  apply ((unit a).pow n).mul_right_cancel
  rw [k,zero_mul]
  have v : into b (f y) = into b (f 0) := by
    rw [← map_into e,← k,map_mul,eq,zero_mul,map_zero,map_zero]
  obtain ⟨m,w⟩ := IsLocalization.Away.exists_of_eq b v
  have : a^m * y = a^m * 0 := h (by rw [map_mul,map_mul,map_pow,e,w])
  apply ((unit a).pow m).mul_left_cancel
  rw [← map_pow, ← map_mul,this, mul_zero,map_zero,mul_zero]

theorem map_hits (e : f a = b) {x : Localization.Away b} {n : ℕ} {y}
    (k : x * into b b ^ n = into b y) (h : y ∈ range f) : x ∈ range (map e) := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨w,g⟩ := ((unit a).pow n).exists_right_inv
  refine ⟨into a z * w, ?_⟩
  apply ((unit b).pow n).mul_right_cancel
  have s : map e (into a a ^ n) = into b b ^ n := by rw [map_pow,map_into,e]
  rw [k, ← s, ← map_mul, mul_assoc, mul_comm w,g,mul_one,map_into]

abbrev door (a : R) : Set (PrimeSpectrum R) := basicOpen a

theorem openDoor (a : R) : IsOpen (door a) := (basicOpen a).isOpen

theorem door_mul (a b : R) : door (a*b) = door a ∩ door b := by
  unfold door; rw [basicOpen_mul]; rfl

theorem door_range (a : R) : range (comap (into a)) = door a :=
  localization_away_comap_range _ _

theorem inside (a : R) (x) : comap (into a) x ∈ door a := by
  rw [← door_range]
  exact mem_range_self _

theorem comap_lift (h : IsUnit (f a)) (x) :
    comap (into a) (comap (lift h) x) = comap f x := by ext; simp

theorem comap_map (e : f a = b) (x) :
    comap (into a) (comap (map e) x) = comap f (comap (into b) x) := by
  ext; simp [map_into]

open Topology
variable {M : Type*} [TopologicalSpace M]

theorem continuous_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h : IsOpenEmbedding f) {g : Y → M} (hg : Continuous (g ∘ f)) :
    ContinuousOn g (range f) := by
  rintro _ ⟨x,rfl⟩
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, ← h.map_nhds_eq]
  exact hg.continuousAt

theorem inside_map (h : IsUnit (f a)) (x) : comap f x ∈ door a := by
  rw [← comap_lift h]; exact inside a _

theorem door_pre (x : PrimeSpectrum S) :
    comap f x ∈ door a ↔ x ∈ door (f a) := Iff.rfl

theorem door_cont {g : PrimeSpectrum R → M} :
    ContinuousOn g (door a) ↔ Continuous (g ∘ comap (into a)) := by
  rw [← door_range]
  exact ⟨fun h => h.comp_continuous (continuous_comap _) (mem_range_self),
    continuous_on (localization_away_isOpenEmbedding _ a)⟩

theorem countable [TopologicalSpace.MetrizableSpace M] [Nonempty M]
    {g : PrimeSpectrum S → M} (hg : ContinuousOn g (door b)) :
    ∃ U : Set S, U.Countable ∧
      ∀ {R : Type} [CommRing R] (f : R →+* S) {a} (_ : f a = b)
        (_ : Function.Injective f) (_ : U ⊆ range f),
        ∃ k : PrimeSpectrum R → M, ContinuousOn k (door a) ∧
          EqOn (k ∘ comap f) g (door b) := by
  obtain ⟨V,v,h⟩ := countable_support ⟨_, door_cont.mp hg⟩
  choose n y eq using fun x : V => clear x.val
  have : Countable V := v
  refine ⟨_,countable_range y,fun f a e i r => ?_⟩
  obtain ⟨k,t⟩ := h _ (map e) (map_inj e i) (fun x hx => map_hits e (eq ⟨x,hx⟩) (r
    (mem_range_self _)))
  let K := Function.extend (comap (into a)) k (fun _ => Classical.ofNonempty)
  have w z : K (comap (into a) z) = k z :=
    (localization_away_isOpenEmbedding _ a).injective.extend_apply ..
  refine ⟨K,door_cont.mpr (k.continuous.congr fun z => (w z).symm), ?_⟩
  rw [← door_range]
  rintro _ ⟨x,rfl⟩
  rw [Function.comp_apply,← comap_map e,w]; exact t x

variable {X Y : Type*} [TopologicalSpace Y] {u : X → Y} {g k : Y → M} {U : Set Y}

theorem dense_mem (d : DenseRange u) (o : IsOpen U) (c : ContinuousOn g U)
    {C} (cl : IsClosed C) (h : ∀ x, u x ∈ U → g (u x) ∈ C) {y} (m : y ∈ U) :
    g y ∈ C :=
  closure_minimal (by rintro _ ⟨_,⟨a,x,rfl⟩,rfl⟩; exact h x a) cl
    (mem_closure_image (c.continuousAt (o.mem_nhds m)) (o.inter_closure ⟨m,d y⟩))

theorem dense_eq [T2Space M] (d : DenseRange u) (o : IsOpen U) (c : ContinuousOn g U)
    (b : ContinuousOn k U) (h : ∀ x, u x ∈ U → g (u x) = k (u x)) : EqOn g k U :=
  fun _ m => dense_mem d o (c.prodMk b) (isClosed_eq continuous_fst continuous_snd) h m

/-! ## Finite-type sections on a principal open -/

private theorem through {A : Type} [CommRing A]
    (p : R →+* S) (j : A →+* S) (inj : Function.Injective j) (h : ∀ x, p x ∈ range j) :
    ∃ q : R →+* A, ∀ x, j (q x) = p x := by
  choose q e using h
  exact ⟨{
    toFun := q
    map_one' := inj (by rw [e,map_one,map_one])
    map_zero' := inj (by rw [e,map_zero,map_zero])
    map_add' := fun _ _ => inj (by rw [e,map_add,map_add,e,e])
    map_mul' := fun _ _ => inj (by rw [e,map_mul,map_mul,e,e])
  },e⟩

/-- Descend a point of a finite-type scheme to the corresponding principal
open on a sufficiently large subring of A. -/
theorem descend {A : Type} [CommRing A]
    (p : R →+* S) (ft : p.FiniteType)
    (i : R →+* A) (a : A) (v : S →+* Localization.Away a)
    (sq : ∀ x, v (p x) = into a (i x)) :
    ∃ V : Set A, V.Finite ∧
      ∀ {B : Type} [CommRing B] (r : R →+* B) (j : B →+* A)
        (_ : ∀ x, j (r x) = i x) (_ : Function.Injective j)
        (_ : V ⊆ range j) (b : B) (_ : j b = a),
        ∃ w : S →+* Localization.Away b, ∀ x, w (p x) = into b (r x) := by
  let := p.toAlgebra
  obtain ⟨⟨G,h⟩⟩ := ft
  choose n y eq using fun x : G => clear (v x.val)
  refine ⟨_,finite_range y,?_⟩
  intro B _ r j k inj t b e
  have m x : v x ∈ (map e).range := by
    refine Algebra.adjoin_induction (p := fun x _ => v x ∈ (map e).range) ?_ ?_ ?_ ?_
      (h ▸ (Algebra.mem_top : x ∈ (⊤ : Subalgebra R S)))
    · exact fun z hz => map_hits e (eq ⟨z,hz⟩) (t (mem_range_self _))
    · intro z; exact ⟨into b (r z), by rw [map_into,k, ← sq]; rfl⟩
    · intro _ _ _ _ g l; rw [map_add]; exact (map e).range.add_mem g l
    · intro _ _ _ _ g l; rw [map_mul]; exact (map e).range.mul_mem g l
  obtain ⟨w,d⟩ := through v (map e) (map_inj e inj) m
  exact ⟨w,fun x => map_inj e inj (by rw [d,sq,map_into,k])⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Ajar
