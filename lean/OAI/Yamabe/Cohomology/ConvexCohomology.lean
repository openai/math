module

public import OAI.Yamabe.Cohomology.SupportedHomotopy
import OAI.Yamabe.Cohomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible

namespace OAI

/-!
# Compactly supported cohomology of convex opens

`thom_unique`: every cocycle compactly supported in an open convex set
is cohomologous there, with compact supports, to a unique multiple of the
Thom cocycle at a specified point.

We first compute cohomology supported on a closed coordinate box
(even a point), constraining one coordinate at a time. The basic mechanism
is the Mayer-Vietoris connecting homomorphism, realized concretely
as left multiplication by the coboundary of a step function. Then we
exhaust the whole space, and finally shrink to fit inside our open.
-/

noncomputable section
namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology Module Yamabe.Fredholm
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- A generator of the cohomology with support in the indicated set
(which may equal the whole space). -/
public structure SupportGenerator (K : Set X) (a : cochainComplex X) : Prop where
  supported : supp a ⊆ K
  closed : (cochainComplex X).d a = 0
  spans : ∀ b : cochainComplex X, supp b ⊆ K → (cochainComplex X).d b = 0 → ∃ q : ℚ, CohomologousOn K b (q • a)
  indep : ∀ q : ℚ, CohomologousOn K (q • a) 0 → q = 0

namespace SupportGenerator

variable {K U V : Set X} {a : cochainComplex X}

private theorem neg (ha : SupportGenerator K a) : SupportGenerator K (-a) where
  supported := by simpa using ha.supported
  closed := by rw [map_neg, ha.closed, neg_zero]
  spans b hb hd := by
    obtain ⟨q,hq⟩ := ha.spans b hb hd
    exact ⟨-q, by simpa⟩
  indep q hq := ha.indep _ (by simpa using hq.neg)

public theorem sign (ha : SupportGenerator K a) (s : ℤˣ) : SupportGenerator K (s • a) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa
  · simpa [Units.neg_smul] using ha.neg

/-- One Mayer-Vietoris step, expressed at the level of generators.

Multiplication by the differential of the step function `e` gives an
isomorphism in cohomology from support `K` to support `U ∩ V`: this
is the Mayer-Vietoris boundary, an isomorphism because both intermediary
groups vanish by hypothesis. We do not introduce the general cohomological
machinery here; just prove preservation of spanning and independence. -/
public theorem crossing (ha : SupportGenerator K a)
    (hU : U ⊆ K) (hV : V ⊆ K)
    (hu : ∀ b : cochainComplex X, supp b ⊆ U → (cochainComplex X).d b = 0 → CohomologousOn U b 0)
    (hv : ∀ b : cochainComplex X, supp b ⊆ V → (cochainComplex X).d b = 0 → CohomologousOn V b 0)
    (e : cochainComplex X) (heu : supp e ∩ K ⊆ U) (hev : supp (1 - e) ∩ K ⊆ V) :
    SupportGenerator (U ∩ V) ((cochainComplex X).d e * a) := by
  have hde : supp ((cochainComplex X).d e) ∩ K ⊆ U ∩ V := by
    have h : supp ((cochainComplex X).d e) ⊆ supp (1-e) := by
      have h' := supp_d (1-e)
      rwa [map_sub, cochainComplex.d_one, zero_sub, supp_neg] at h'
    exact fun _ hx => ⟨heu ⟨supp_d _ hx.1,hx.2⟩, hev ⟨h hx.1,hx.2⟩⟩
  have hsU (b : cochainComplex X) (hb : supp b ⊆ K) : supp (e * b) ⊆ U :=
    (supp_mul ..).trans (fun _ h => heu ⟨h.1,hb h.2⟩)
  have hsV (b : cochainComplex X) (hb : supp b ⊆ K) : supp ((1-e) * b) ⊆ V :=
    (supp_mul ..).trans (fun _ h => hev ⟨h.1,hb h.2⟩)
  constructor
  · exact (supp_mul ..).trans (fun _ h => hde ⟨h.1,ha.supported h.2⟩)
  · simp [cochainComplex.d_mul, ha.closed]
  · intro c hc dc
    obtain ⟨p,hp,dp⟩ := hu c (hc.trans inter_subset_left) dc
    obtain ⟨r,hr,dr⟩ := hv c (hc.trans inter_subset_right) dc
    let b := p - r
    have hb := (supp_sub p r).trans (union_subset (hp.trans hU) (hr.trans hV))
    have db : (cochainComplex X).d b = 0 := by simp [b, dp, dr]
    obtain ⟨q,hq⟩ := ha.spans b hb db
    refine ⟨q, ?_⟩
    rw [← mul_smul_comm]
    refine CohomologousOn.trans ?_ ((hq.mul_left (by simp)).mono hde)
    refine ⟨p - e * b, subset_inter ?_ ?_, ?_⟩
    · exact (supp_sub ..).trans (union_subset hp (hsU b hb))
    · have h : p - e * b = r + (1-e) * b := by rw [sub_mul, one_mul]; unfold b; abel
      rw [h]
      exact (supp_add ..).trans (union_subset hr (hsV b hb))
    · rw [map_sub, dp, sub_zero, cochainComplex.d_mul, db, mul_zero, add_zero]
  · intro q hq
    apply ha.indep
    let b := q • a
    have hb : supp b ⊆ K := (supp_smul ..).trans ha.supported
    have db : (cochainComplex X).d b = 0 := by simp [b,ha.closed]
    rw [← mul_smul_comm] at hq
    change CohomologousOn (U ∩ V) ((cochainComplex X).d e * b) 0 at hq
    obtain ⟨c,hc,dc⟩ := hq
    let p := e * b - c
    have hp : supp p ⊆ U :=
      (supp_sub ..).trans (union_subset (hsU b hb) (hc.trans inter_subset_left))
    have dp : (cochainComplex X).d p = 0 := by simp [p,cochainComplex.d_mul,db,dc]
    have hr : supp (b-p) ⊆ V := by
      rw [show b-p = (1-e)*b+c by rw [sub_mul, one_mul]; unfold p; abel]
      exact (supp_add ..).trans (union_subset (hsV b hb) (hc.trans inter_subset_right))
    have h := ((hv (b-p) hr (by simp [db,dp])).mono hV).add ((hu p hp dp).mono hU)
    simpa using h

private theorem one [ContractibleSpace X] : SupportGenerator univ (1 : cochainComplex X) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨subset_univ _, cochainComplex.d_one, ?_, ?_⟩
  · intro b _ db
    let q := H.point ((cochainComplex X).cl b) x
    have h : (cochainComplex X).cl b = (cochainComplex X).cl (q • 1) := by
      rw [map_smul, cochainComplex.cl_one]
      exact H.eq_smul_point_of_contractible _ x
    obtain ⟨z,dz⟩ := ((cochainComplex X).cl_eq db (by simp)).mp h
    exact ⟨q,z,subset_univ _,dz⟩
  · rintro q ⟨z,_,dz⟩
    simpa using (congrFun (congrArg cochainComplex.point dz) x).symm

end SupportGenerator

namespace ThomCocycle

variable {n : ℕ}

private theorem coord_ofFn (f : C(X, Fin n → ℝ)) :
    coord f = (List.ofFn fun i : Fin n => cochainComplex.pull ((ContinuousMap.eval i).comp f) edge).prod := by
  induction n with
  | zero => simp [coord_zero]
  | succ n ih =>
    rw [coord_succ, ih, List.ofFn_succ, List.prod_cons]
    rfl

private def region (f : X ≃ₜ (Fin n → ℝ)) (r : ℝ) (l : List (Fin n)) : Set X :=
  {x | ∀ j ∈ l, f x j ∈ Icc (-r) r}

private theorem acyclic (f : X ≃ₜ (Fin n → ℝ)) (r : ℝ)
    {l : List (Fin n)} {i : Fin n} (hi : i ∉ l)
    (s : Set ℝ) (hs : Convex ℝ sᶜ) (z : ℝ) (hz : z ∉ s) :
    ∀ b : cochainComplex X, supp b ⊆ region f r l ∩ {x | f x i ∈ s} →
      (cochainComplex X).d b = 0 → CohomologousOn (region f r l ∩ {x | f x i ∈ s}) b 0 := by
  intro b hb db
  let q (p : I × X) := (1 - (p.1:ℝ)) * f p.2 i + (p.1:ℝ) * z
  let h : C(I × X, X) := .mk
    (fun p => f.symm (Function.update (f p.2) i (q p)))
    (f.symm.continuous.comp ((f.continuous.comp continuous_snd).update i
      (by unfold q; fun_prop)))
  have hf t x : f (h (t,x)) = Function.update (f x) i (q (t,x)) :=
    f.apply_symm_apply _
  have hqi t x (hx : h (t,x) ∈ supp b) : q (t,x) ∈ s := by
    have hu : f (h (t,x)) i ∈ s := (hb hx).2
    rwa [hf, Function.update_self] at hu
  let g : C(X,X) := h.comp ((ContinuousMap.const X 1).prodMk (.id X))
  have hg : cochainComplex.pull g b = 0 := supp_eq_empty.mp (eq_empty_of_forall_notMem fun x hx => by
    have hx' : g x ∈ supp b := supp_pull _ _ hx
    exact hz (by simpa [q] using hqi 1 x hx'))
  suffices CohomologousOn (region f r l ∩ {x | f x i ∈ s}) (cochainComplex.pull (.id X) b) (cochainComplex.pull g b)
    by simpa only [cochainComplex.pull_id, hg]
  refine CohomologousOn.homotopy _ g h (fun x => ?_) (fun _ => rfl) db ?_
  · apply f.injective
    simp [hf, q]
  · intro t x hx
    refine ⟨?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      have hu := (hb hx).1 j hj
      rwa [hf, Function.update_of_ne hji] at hu
    · change f x i ∈ s
      by_contra hn
      exact hs hn hz (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _) (hqi t x hx)

/-- Computation on boxes by Mayer-Vietoris in each coordinate. -/
public theorem coord_box (f : X ≃ₜ (Fin n → ℝ)) (r : ℝ) (hr : 0 ≤ r) :
    SupportGenerator (f ⁻¹' Metric.closedBall 0 r) (coord ⟨f,f.continuous⟩) := by
  let p (i : Fin n) : C(X,ℝ) := (ContinuousMap.eval i).comp ⟨f,f.continuous⟩
  have main (l : List (Fin n)) (hl : l.Nodup) :
      SupportGenerator (region f r l) ((l.map fun i => cochainComplex.pull (p i) edge).prod) := by
    induction l with
    | nil =>
      have := f.contractibleSpace
      simpa [region] using SupportGenerator.one (X := X)
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      let U := region f r l ∩ {x | f x i ∈ Ici (-r)}
      let V := region f r l ∩ {x | f x i ∈ Iic r}
      have huv : region f r (i :: l) = U ∩ V := by
        ext x
        simp [region,U,V]
        tauto
      have hd : (cochainComplex X).d (cochainComplex.pull (p i) step) = cochainComplex.pull (p i) edge := by rw [cochainComplex.d_pull, d_step]
      rw [huv, List.map_cons, List.prod_cons, ← hd]
      refine (ih hl).crossing inter_subset_left inter_subset_left ?_ ?_ _ ?_ ?_
      · exact acyclic f r hi (Ici (-r)) (by simpa using convex_Iio (-r)) (-r-1)
          (not_le_of_gt (sub_one_lt (-r)))
      · exact acyclic f r hi (Iic r) (by simpa using convex_Ioi r) (r+1)
          (not_le_of_gt (lt_add_one r))
      · rintro x ⟨hx,hk⟩
        have hp : 0 ≤ p i x := supp_step (supp_pull _ _ hx)
        exact ⟨hk, (neg_nonpos.mpr hr).trans hp⟩
      · rw [← map_one (cochainComplex.pull (p i)), ← map_sub]
        rintro x ⟨hx,hk⟩
        have hp : p i x ≤ 0 := supp_one_sub_step (supp_pull _ _ hx)
        exact ⟨hk, hp.trans hr⟩
  have he : f ⁻¹' Metric.closedBall 0 r = region f r (List.ofFn id) := by
    ext x
    simp [pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs, abs_le, region]
  rw [he, coord_ofFn]
  simpa only [List.map_ofFn, Function.comp_id] using
    main (List.ofFn id) (List.nodup_ofFn.mpr Function.injective_id)

end ThomCocycle

open ThomCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exhaust (o : LinearOrientation E) (x : E) :
    SupportGenerator {x} (thom o x) ∧
    ∀ K : Set E, IsCompact K →
      ∃ L, K ⊆ L ∧ IsCompact L ∧ SupportGenerator L (thom o x) := by
  let b := finBasis ℝ E
  let f := (Homeomorph.subRight x).trans b.equivFun.toContinuousLinearEquiv.toHomeomorph
  have h (r : ℝ) (hr : 0 ≤ r) :
      SupportGenerator (f ⁻¹' Metric.closedBall 0 r) (thom o x) := by
    rw [thom_def, signedCoord]
    exact (coord_box f r hr).sign _
  constructor
  · have fx : f x = 0 := by
      change b.equivFun (x - x) = _
      rw [sub_self, map_zero]
    have he : f ⁻¹' {f x} = {x} := by ext y; exact f.injective.eq_iff
    simpa [← fx, he] using h 0 le_rfl
  · intro K hK
    obtain ⟨r,hr⟩ := (hK.image f.continuous).isBounded.subset_closedBall 0
    exact ⟨_, image_subset_iff.mp (hr.trans (Metric.closedBall_subset_closedBall
        (le_max_left r 0))),
      f.isCompact_preimage.mpr (isCompact_closedBall _ _), h _ (le_max_right ..)⟩

/-- The Thom point is a generator for support exactly there. -/
public theorem thom_point (o : LinearOrientation E) (x : E) : SupportGenerator {x} (thom o x) :=
  (exhaust o x).1

/-- Nonvanishing against all compact primitives. -/
public theorem thom_indep (o : LinearOrientation E) (x : E) (q : ℚ)
    (b : cochainComplex E) (hk : IsCompact (supp b)) (hd : (cochainComplex E).d b = q • thom o x) :
    q = 0 := by
  obtain ⟨_, hs, _, hgen⟩ := (exhaust o x).2 _ hk
  exact hgen.indep q ⟨b,hs,by rwa [sub_zero]⟩

omit [FiniteDimensional ℝ E] in
/-- In a convex open, if a compactly supported primitive exists
in the ambient space, then there is also one supported inside. -/
public theorem primitive_in_convex {U : Set E}
    (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (b : cochainComplex E) (hk : IsCompact (supp b)) (hs : supp ((cochainComplex E).d b) ⊆ U) :
    ∃ c : cochainComplex E, IsCompact (supp c) ∧ supp c ⊆ U ∧ (cochainComplex E).d c = (cochainComplex E).d b := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨h,h0,⟨K,hK,hKU,h1⟩,hh⟩ := expanding_homotopy hU hc hx hk
  obtain ⟨L,hL,hLU,hd⟩ :=
    hh _ (hk.of_isClosed_subset (isClosed_supp _) (supp_d _)) hs
  let g : C(E,E) := h.comp ((ContinuousMap.const E 1).prodMk (.id E))
  obtain ⟨p,hp,dp⟩ := CohomologousOn.homotopy (.id E) g h h0 (fun _ => rfl)
    ((cochainComplex E).d_comp_d b) hd
  have hb : supp (cochainComplex.pull g b) ⊆ K :=
    (supp_pull ..).trans (fun y hy => h1 y hy)
  have hp' := (supp_add p (cochainComplex.pull g b)).trans (union_subset_union hp hb)
  exact ⟨_, (hL.union hK).of_isClosed_subset (isClosed_supp _) hp',
    hp'.trans (union_subset hLU hKU), by
      rw [map_add, dp, cochainComplex.pull_id, cochainComplex.d_pull, sub_add_cancel]⟩

/-- Computation of compactly supported cohomology in a convex open set,
without any purity assumption. -/
public theorem thom_unique (o : LinearOrientation E) (x : E) {U : Set E}
    (hU : IsOpen U) (hc : Convex ℝ U) (hx : x ∈ U)
    (a : cochainComplex E) (hk : IsCompact (supp a)) (hs : supp a ⊆ U) (hd : (cochainComplex E).d a = 0) :
    ∃! q : ℚ, ∃ b : cochainComplex E, IsCompact (supp b) ∧ supp b ⊆ U ∧
      (cochainComplex E).d b = a - q • thom o x := by
  obtain ⟨_,hi,hK,hgen⟩ := (exhaust o x).2 _ hk
  obtain ⟨q,p,hp,dp⟩ := hgen.spans a hi hd
  have pk := hK.of_isClosed_subset (isClosed_supp _) hp
  refine ⟨q, ?_, ?_⟩
  · have ps : supp ((cochainComplex E).d p) ⊆ U := by
      rw [dp]
      exact (supp_sub ..).trans (union_subset hs ((supp_smul ..).trans
        ((supp_thom ..).trans (singleton_subset_iff.mpr hx))))
    obtain ⟨b,hb,hb',db⟩ := primitive_in_convex hU hc ⟨_,hx⟩ p pk ps
    exact ⟨b,hb,hb',db.trans dp⟩
  · rintro q' ⟨p',pk',_,dp'⟩
    apply sub_eq_zero.mp
    exact thom_indep o x _ (p-p')
      ((pk.union pk').of_isClosed_subset (isClosed_supp _) (supp_sub ..))
      (by rw [map_sub, dp, dp', sub_smul]; abel)

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
