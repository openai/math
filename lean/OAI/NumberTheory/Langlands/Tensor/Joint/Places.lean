module

public import OAI.NumberTheory.Langlands.Tensor.Joint.Compact
public import OAI.NumberTheory.Langlands.PlacesRestrict
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.PlacesCenter
import OAI.NumberTheory.Langlands.HeightInvariance

/-! Arithmetic used in mixing the place laws. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Joint

open Langlands

open Finset _root_.NumberField MeasureTheory
open scoped Classical BigOperators


variable {X K L A : Type} [PseudoMetricSpace X] [Field K] [NumberField K]
  [Field L] [NumberField L] [Field A] {p : Nat.Primes}

private theorem embed (v : FinPlace K) (hp : v.p = p) :
    ∃ f : K →+* Cp p, ∀ x, ‖f x‖ = v.toPlace.abv x := by
  subst p
  obtain ⟨g,h⟩ := v.exists_cp_isometry
  refine ⟨g.comp (algebraMap K v.Comp), fun x => ?_⟩
  simpa [v.toPlace.norm_algebraMap] using h.dist_eq (algebraMap K v.Comp x) 0

theorem extend [CharZero A] [IsAlgClosure ℚ A] (j : K →+* A) (v : FinPlace K) :
    ∃ f : A →+* Cp v.p, ∀ x, ‖f (j x)‖ = v.toPlace.abv x := by
  obtain ⟨g,h⟩ := embed v rfl
  let := j.toAlgebra
  let := g.toAlgebra
  have : Algebra.IsAlgebraic ℚ A := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic K A := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let f : A →ₐ[K] Cp v.p := IsAlgClosed.lift
  refine ⟨f.toRingHom, fun x => ?_⟩
  change ‖f (algebraMap K A x)‖ = _
  rw [f.commutes]
  exact h x

private theorem induce (f : K →+* Cp p) :
    ∃ v : FinPlace K, v.p = p ∧ ∀ x, ‖f x‖ = v.toPlace.abv x := by
  apply FinPlace.exists_of_hom
  rw [← map_natCast (algebraMap ℚ_[p.val] (Cp p)), norm_algebraMap', Padic.norm_p]

theorem induces (j : K →+* A) (s : Pair X A p) :
    ∃ v : FinPlace K, v.p = p ∧ s ∈ event j v := by
  obtain ⟨f,_,_,h,_⟩ := s.realized
  obtain ⟨v,a,b⟩ := induce (f.comp j)
  exact ⟨v,a,fun x => by rw [h]; exact b x⟩

theorem unique {j : K →+* A} {s : Pair X A p} {v w : FinPlace K}
    (hv : s ∈ event j v) (hw : s ∈ event j w) : v = w :=
  Place.finite.inj (Place.ext (fun x => (hv x).symm.trans (hw x)))

theorem clopen (j : K →+* A) (v : FinPlace K) :
    IsClopen (event j v : Set (Pair X A p)) := by
  have closed w : IsClosed (event j w : Set (Pair X A p)) := by
    rw [event, Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq
      ((continuous_apply (j x)).comp embedding.continuous.fst) continuous_const)
  refine ⟨closed v,?_⟩
  rw [← isClosed_compl_iff]
  let r := (FinPlace.placesOver K p).erase v
  have eq : (event j v : Set (Pair X A p))ᶜ = ⋃ w ∈ r, event j w := by
    ext s
    rw [Set.mem_iUnion₂]
    constructor
    · intro h
      obtain ⟨w,hp,mem⟩ := induces j s
      exact ⟨w, mem_erase.mpr ⟨by rintro rfl; exact h mem, by simpa⟩,mem⟩
    · rintro ⟨w,hw,mem⟩ hv
      exact (mem_erase.mp hw).1 (unique mem hv)
  rw [eq]
  exact r.finite_toSet.isClosed_biUnion (fun w _ => closed w)

private theorem rat_unique (v w : FinPlace ℚ) (h : w.p = v.p) : w = v := by
  obtain ⟨f,a⟩ := embed w h
  obtain ⟨g,b⟩ := embed v rfl
  rw [Subsingleton.elim f g] at a
  exact Place.finite.inj (Place.ext (fun x => (a x).symm.trans (b x)))

theorem total (K : Type) [Field K] [NumberField K] (p) :
    ∑ w ∈ FinPlace.placesOver K p, w.toPlace.weight = 1 := by
  obtain ⟨v,h,_⟩ := induce (algebraMap ℚ (Cp p))
  have eq : FinPlace.placesOver K p = v.over (algebraMap ℚ K) := by
    ext w
    rw [FinPlace.mem_placesOver, FinPlace.mem_over,
      ← w.p_restrict (algebraMap ℚ K), ← h]
    exact ⟨rat_unique v _, congrArg _⟩
  rw [eq, FinPlace.sum_weight_over, Place.weight_rat]

theorem fiber (i : K →+* L) (v : FinPlace K) (h : v.p = p) :
    ∑ w ∈ FinPlace.placesOver L p,
      w.toPlace.weight * (if w.restrict i = v then 1 else 0) =
      v.toPlace.weight := by
  simp_rw [mul_ite,mul_one,mul_zero,← sum_filter]
  convert FinPlace.sum_weight_over v i using 2
  ext w
  rw [mem_filter, FinPlace.mem_placesOver, FinPlace.mem_over, ← w.p_restrict i]
  exact and_iff_right_of_imp (fun e => (congrArg _ e).trans h)

theorem ceiling_comp (i : K →+* L) {α} [Finite α] (t : α → K) :
    ceilingArch (i ∘ t) = ceilingArch t := by
  unfold ceilingArch
  rw [← sum_fiberwise univ (fun w : InfinitePlace L => w.comap i)]
  refine sum_congr rfl fun v _ => ?_
  rw [← Place.sum_weight_over v.toPlace i, sum_mul]
  apply sum_bij (fun w _ => w.toPlace)
  · intro w h
    rw [Place.mem_over, Place.restrict_infinite, (mem_filter.mp h).2]
  · exact fun _ _ _ _ => Place.infinite.inj
  · intro w h
    rw [Place.mem_over] at h
    cases w with
    | finite => rw [Place.restrict_finite] at h; contradiction
    | infinite w =>
      rw [Place.restrict_infinite] at h
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,Place.infinite.inj h⟩,rfl⟩
  · intro w h
    rw [Place.logF_comp, Place.restrict_infinite, (mem_filter.mp h).2]

end OAI.NumberTheory.Langlands.Tensor.Joint
