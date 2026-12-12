module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Dual
public import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
public import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI
public import OAI.NumberTheory.Transcendence.Geo.Betti.Normal

/-!
# Trace on a compact pair

Assembly node `TracePurity`. Use `CompactPair` as receiver.
-/

@[expose] public section
noncomputable section

open Set Topology Function

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

variable {X D U Y E V : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace V]
  {b : C(D, X)} {j : C(U, X)}
  {c : C(E, Y)} {k : C(V, Y)}
  {d : ℕ} {R A : Type}

lemma NearSupp.bijective_of_eq (R : Type) [Ring R] {S : Set X} {T : Set U}
    (h : NearSupp S j) (e : j ⁻¹' S = T) (i : ℤ) :
    Bijective (subPull R j (show MapsTo j T S from fun _ hx => e.ge hx) i) := by
  subst T; exact h.bijective R i

variable [Plots U] [Plots V] [CommRing R] [CommRing A]

namespace CompactPair

lemma absolute [CompactSpace U] (hU : BettiRegular U) (dim : PureDim U d) :
    CompactPair (subVal ∅) (.id U) d :=
  ⟨.val hU .discrete .id (fun x _ => ⟨x,rfl⟩),
    disjoint_left.mpr (by rintro _ ⟨x,_⟩ _; exact x.2),inferInstance,dim⟩

variable (p : CompactPair b j d)
include p

lemma range_eq : range b = (range j)ᶜ :=
  le_antisymm (fun _ hx => disjoint_left.mp p.disjoint hx)
    (compl_subset_comm.mp p.cover)

lemma closedEmbedding : IsClosedEmbedding b :=
  ⟨p.embedding,p.range_eq ▸ p.openEmbedding.isOpen_range.isClosed_compl⟩

lemma regular_open : BettiRegular U := p.regular.of_isOpenEmbedding p.openEmbedding

lemma pure_singleton (x : U) : PureSupport d ({x} : Set U) :=
  .singleton p.regular_open (p.dim x)

lemma avoid_point (x : U) : range b ⊆ {j x}ᶜ := by
  rw [p.range_eq]
  exact compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_range_self x))

lemma near_point (x : U) : NearSupp {j x}ᶜ j := by
  have := p.regular.t2
  exact p.near (p.avoid_point x) isClosed_singleton.isOpen_compl

lemma preimage_point (x : U) : j ⁻¹' {j x}ᶜ = {x}ᶜ :=
  Set.ext fun _ => not_congr p.openEmbedding.injective.eq_iff

lemma mapsTo_point (x : U) : MapsTo j {x}ᶜ {j x}ᶜ := fun _ hx => (p.preimage_point x).ge hx

variable (R)

/-- Point class, supported at the point. -/
def localPoint (p : CompactPair b j d) (x : U) : subH R {j x}ᶜ (2*d) :=
  ((p.near_point x).bijective_of_eq R (p.preimage_point x) _).2 (theta R d {x}) |>.choose

lemma subPull_localPoint (x : U) :
    subPull R j (p.mapsTo_point x) _ (p.localPoint R x) = theta R d {x} :=
  ((p.near_point x).bijective_of_eq R (p.preimage_point x) _).2 (theta R d {x}) |>.choose_spec

/-- Point class in the relative cohomology. -/
def point (p : CompactPair b j d) (x : U) : relCohom R b (2*d) :=
  fromSub R b (p.avoid_point x) _ (p.localPoint R x)

variable {R}

lemma localPoint_unique (x : U) {a : subH R {j x}ᶜ (2*d)}
    (h : subPull R j (p.mapsTo_point x) _ a = theta R d {x}) :
    a = p.localPoint R x :=
  ((p.near_point x).bijective_of_eq R (p.preimage_point x) _).1
    (h.trans (p.subPull_localPoint R x).symm)

lemma isTrace_iff (tr : relCohom R b (2*d) →ₗ[R] R) :
    IsTrace b j d tr ↔ ∀ x, tr (p.point R x) = 1 :=
  ⟨fun h x => h x _ _ _ (p.subPull_localPoint R x),
   fun h x _ _ _ e => (p.localPoint_unique x e).symm ▸ h x⟩

variable [ThetaPurity]

lemma relPostH_localPoint (σ : R →+* A) (x : U) :
    relPostH _ σ.toSemilinearMap _ (p.localPoint R x) = p.localPoint A x :=
  p.localPoint_unique _ (by
    rw [← relPostH_subPull,p.subPull_localPoint R,(p.pure_singleton x).relPostH_theta])

lemma relPostH_point (σ : R →+* A) (x : U) :
    relPostH _ σ.toSemilinearMap _ (p.point R x) = p.point A x := by
  rw [point,relPostH_fromSub,p.relPostH_localPoint,point]

variable (R)

lemma relPullH_point (q : CompactPair c k d)
    (f : C(X, Y)) (r : C(D, E)) (e : f.comp b = c.comp r)
    (t : C(U, V)) (sq : f.comp j = k.comp t)
    (it : Injective t) (x : U) (ht : HolIsoAt t x) :
    relPullH R b c f r e _ (q.point R (t x)) = p.point R x := by
  have tr := (q.pure_singleton (t x)).normal.transverse (f := t)
    (Set.ext fun _ => it.eq_iff : _ = {x}) (by rintro _ rfl; exact ht)
  have m : MapsTo f {j x}ᶜ {k (t x)}ᶜ := by
    intro z hz h
    by_cases hb : z ∈ range b
    · obtain ⟨a,rfl⟩ := hb
      exact q.avoid_point _ (mem_range_self (r a)) ((DFunLike.congr_fun e a).symm.trans h)
    · obtain ⟨a,rfl⟩ := p.cover hb
      exact hz (congrArg j (it (q.openEmbedding.injective ((DFunLike.congr_fun sq a).symm.trans h))))
  rw [point,relPullH_fromSub _ (p.avoid_point x) _ _ _ _ _ m,point]
  refine congrArg _ (p.localPoint_unique _ ?_)
  simp only [subPull_comp_apply,sq]
  rw [← subPull_comp_apply R t tr.compl k (q.mapsTo_point (t x)),q.subPull_localPoint R]
  exact (p.pure_singleton x).subPull_theta R (q.pure_singleton _) tr

set_option backward.isDefEq.respectTransparency.types false in
lemma point_shrink {c : C(E, X)} {k : C(V, X)} (q : CompactPair c k d)
    (r : C(D, E)) (e : b = c.comp r)
    (t : C(V, U)) (sq : k = j.comp t)
    (x : V) (ht : HolIsoAt t x) :
    relPullH R b c (.id X) r e _ (q.point R x) = p.point R (t x) := by
  subst k
  have it : Injective t := q.openEmbedding.injective.of_comp (f := j)
  have tr := (p.pure_singleton (t x)).normal.transverse (f := t)
    (Set.ext fun _ => it.eq_iff : _ = {x}) (by rintro _ rfl; exact ht)
  have eq : p.localPoint R (t x) = q.localPoint R x := by
    apply q.localPoint_unique
    refine (subPull_comp_apply R t tr.compl j (p.mapsTo_point _) _).symm.trans ?_
    rw [p.subPull_localPoint R]
    exact (q.pure_singleton x).subPull_theta R (p.pure_singleton _) tr
  rw [point,relPullH_fromSub _ (p.avoid_point (t x)) _ _ _ _ _ (fun _ hx => hx),point,eq]
  erw [subPull_id]; rfl

lemma localPoint_eq_theta [Plots X] (hx : PureDim X d)
    (x : U) (hj : HolIsoAt j x) :
    p.localPoint R x = theta R d {j x} := by
  have s := PureSupport.singleton p.regular (hx (j x))
  have tr := s.normal.transverse (f := j)
    (Set.ext fun _ => p.openEmbedding.injective.eq_iff : _ = {x}) (by rintro _ rfl; exact hj)
  exact (p.localPoint_unique x ((p.pure_singleton x).subPull_theta R s tr)).symm

lemma πH_point [Plots X] (hx : PureDim X d) (x : U) (hj : HolIsoAt j x) :
    πH R b _ (p.point R x) = πH R _ _ (theta R d {j x}) := by
  rw [point,πH_fromSub,p.localPoint_eq_theta R hx x hj]

end CompactPair

structure HasTopTrace (R : Type) [CommRing R] (p : CompactPair b j d) : Prop where
  span : Submodule.span R (range (p.point R)) = ⊤
  joined {x y : U} : Joined x y → p.point R x = p.point R y
  exists_trace : ∃ tr, IsTrace (R := R) b j d tr
  high {i : ℤ} : 2*d < i → Subsingleton (relCohom R b i)

class TracePurity : Prop extends ThetaPurity where
  has_top_trace (R : Type) [CommRing R] {X D U : Type}
    [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U] [Plots U]
    {b : C(D, X)} {j : C(U, X)} {d : ℕ} (p : CompactPair b j d) :
    HasTopTrace R p

variable [TracePurity]

namespace CompactPair

variable (p : CompactPair b j d)
include p

section

variable (R)

lemma span_point : Submodule.span R (range (p.point R)) = ⊤ :=
  (TracePurity.has_top_trace R p).span

lemma point_joined {x y : U} (h : Joined x y) : p.point R x = p.point R y :=
  (TracePurity.has_top_trace R p).joined h

lemma subsingleton {i : ℤ} (hi : 2*d < i) : Subsingleton (relCohom R b i) :=
  (TracePurity.has_top_trace R p).high hi

theorem isTrace : IsTrace b j d (traceMap R b j d) :=
  Classical.epsilon_spec (TracePurity.has_top_trace R p).exists_trace

lemma traceMap_point (x : U) : traceMap R b j d (p.point R x) = 1 :=
  (p.isTrace_iff _).mp (p.isTrace R) x

lemma traceMap_bijective [ConnectedSpace U] : Bijective (traceMap R b j d) := by
  have := p.regular_open.slc
  have : PathConnectedSpace U := .of_locallyPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  let s := LinearMap.toSpanSingleton R _ (p.point R x)
  have e : s ∘ₗ traceMap R b j d = .id := by
    refine LinearMap.ext_on_range (p.span_point R) fun y => ?_
    simp [s,p.point_joined R (PathConnectedSpace.joined x y),p.traceMap_point R]
  have l : LeftInverse s (traceMap R b j d) := DFunLike.congr_fun e
  exact ⟨l.injective,fun a => ⟨s a,by simp [s,p.traceMap_point R]⟩⟩

end

lemma traceMap_unique (t : relCohom R b (2*d) →ₗ[R] R) (h : ∀ x, t (p.point R x) = 1) :
    t = traceMap R b j d :=
  LinearMap.ext_on_range (p.span_point R) fun x => (h x).trans (p.traceMap_point R x).symm

lemma traceMap_relPostH (σ : R →+* A) (a : relCohom R b (2*d)) :
    traceMap A b j d (relPostH b σ.toSemilinearMap _ a) = σ (traceMap R b j d a) := by
  have e : traceMap A b j d ∘ₛₗ relPostH b σ.toSemilinearMap _ =
      σ.toSemilinearMap ∘ₛₗ traceMap R b j d := by
    refine LinearMap.ext_on_range (p.span_point R) fun x => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,p.relPostH_point,p.traceMap_point A,p.traceMap_point R]
    exact (map_one σ).symm
  exact DFunLike.congr_fun e a

lemma traceMap_relPullH (q : CompactPair c k d)
    (f : C(X, Y)) (r : C(D, E)) (e : f.comp b = c.comp r)
    (t : C(U, V)) (sq : f.comp j = k.comp t)
    (bt : Bijective t) (ht : ∀ x, HolIsoAt t x) (a : relCohom R c (2*d)) :
    traceMap R b j d (relPullH R b c f r e _ a) = traceMap R c k d a := by
  refine DFunLike.congr_fun (q.traceMap_unique (traceMap R b j d ∘ₗ relPullH _ _ _ _ _ e _) ?_) a
  intro y; obtain ⟨x,rfl⟩ := bt.2 y
  rw [LinearMap.comp_apply,p.relPullH_point R q f r e t sq bt.1 x (ht x),p.traceMap_point R]

lemma traceMap_shrink {c : C(E, X)} {k : C(V, X)} (q : CompactPair c k d)
    (r : C(D, E)) (e : b = c.comp r)
    (t : C(V, U)) (sq : k = j.comp t)
    (ht : ∀ x, HolIsoAt t x) (a : relCohom R c (2*d)) :
    traceMap R b j d (relPullH R b c (.id X) r e _ a) = traceMap R c k d a := by
  refine DFunLike.congr_fun (q.traceMap_unique
    (traceMap R b j d ∘ₗ relPullH _ _ _ (.id X) _ e _) ?_) a
  intro x
  rw [LinearMap.comp_apply,p.point_shrink R q r e t sq x (ht x),p.traceMap_point R]

variable [SupportProducts] {i l : ℤ} (h : i+l=2*d)

lemma dualPair_relPostH (σ : R →+* A) (a : cohom R U i) (v : relCohom R b l) :
    dualPair b j d h (postH U σ.toSemilinearMap i a) (relPostH b σ.toSemilinearMap l v) =
      σ (dualPair b j d h a v) := by
  rw [dualPair_apply,dualPair_apply,← p.relPostH_supportCup,p.traceMap_relPostH]

lemma dualPair_relPullH (q : CompactPair c k d)
    (f : C(X, Y)) (r : C(D, E)) (e : f.comp b = c.comp r)
    (t : C(U, V)) (sq : f.comp j = k.comp t)
    (bt : Bijective t) (ht : ∀ x, HolIsoAt t x)
    (a : cohom R V i) (v : relCohom R c l) :
    dualPair b j d h (pullH R t i a) (relPullH R b c f r e l v) =
      dualPair c k d h a v := by
  rw [dualPair_apply,dualPair_apply,
    ← p.relPullH_supportCup h q.toSupportPair _ _ _ _ sq,
    p.traceMap_relPullH q _ _ _ _ sq bt ht]

lemma dualPair_shrink {c : C(E, X)} {k : C(V, X)} (q : CompactPair c k d)
    (r : C(D, E)) (e : b = c.comp r)
    (t : C(V, U)) (sq : k = j.comp t)
    (ht : ∀ x, HolIsoAt t x)
    (a : cohom R U i) (v : relCohom R c l) :
    dualPair b j d h a (relPullH R b c (.id X) r e l v) =
      dualPair c k d h (pullH R t i a) v := by
  rw [dualPair_apply,dualPair_apply,
    ← p.supportCup_shrink h q.toSupportPair _ _ _ sq,
    p.traceMap_shrink q _ _ _ sq ht]

end CompactPair

section Absolute

variable [CompactSpace U] (hU : BettiRegular U) (dim : PureDim U d)
include hU dim

variable (R) in
theorem compactTrace_theta (x : U) :
    compactTrace R U d (πH R _ _ (theta R d {x})) = 1 := by
  have p := CompactPair.absolute hU dim
  let e := LinearEquiv.ofBijective _ (πH_isEmpty R (subVal (∅ : Set U)) (2*d))
  suffices ∃ t : cohom R U (2*d) →ₗ[R] R, ∀ y : U, t (πH R _ _ (theta R d {y})) = 1 from
    Classical.epsilon_spec this x
  refine ⟨traceMap R (subVal ∅) (.id U) d ∘ₗ e.symm.toLinearMap,fun y => ?_⟩
  have he : e (p.point R y) = πH R _ _ (theta R d {y}) := p.πH_point R dim y .id
  rw [← he,LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply,p.traceMap_point R]

variable (R) in
lemma span_theta :
    Submodule.span R (range (fun x : U => πH R _ _ (theta R d {x}))) = ⊤ := by
  have p := CompactPair.absolute hU dim
  have e : πH R (subVal ∅) _ ∘ p.point R = fun x => πH R _ _ (theta R d {x}) :=
    funext fun x => p.πH_point R dim x .id
  rw [← e,range_comp,Submodule.span_image,p.span_point R,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (πH_isEmpty R _ _).2

lemma compactTrace_unique (t : cohom R U (2*d) →ₗ[R] R)
    (h : ∀ x : U, t (πH R _ _ (theta R d {x})) = 1) :
    t = compactTrace R U d :=
  LinearMap.ext_on_range (span_theta R hU dim) fun x =>
    (h x).trans (compactTrace_theta R hU dim x).symm

lemma compactTrace_postH (σ : R →+* A) (a : cohom R U (2*d)) :
    compactTrace A U d (postH U σ.toSemilinearMap _ a) = σ (compactTrace R U d a) := by
  have e : compactTrace A U d ∘ₛₗ postH U σ.toSemilinearMap _ =
      σ.toSemilinearMap ∘ₛₗ compactTrace R U d := by
    refine LinearMap.ext_on_range (span_theta R hU dim) fun x => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,postH_πH,
      (PureSupport.singleton hU (dim x)).relPostH_theta, compactTrace_theta A hU dim,
      compactTrace_theta R hU dim]
    exact (map_one σ).symm
  exact DFunLike.congr_fun e a

lemma compactTrace_pullH [CompactSpace V] (hV : BettiRegular V) (dim' : PureDim V d)
    (t : C(U, V)) (bt : Bijective t) (ht : ∀ x, HolIsoAt t x) (a : cohom R V (2*d)) :
    compactTrace R U d (pullH R t _ a) = compactTrace R V d a := by
  refine DFunLike.congr_fun (compactTrace_unique hV dim' (compactTrace R U d ∘ₗ pullH R t _) ?_) a
  intro y; obtain ⟨x,rfl⟩ := bt.2 y
  have s := PureSupport.singleton hV (dim' (t x))
  have tr := s.normal.transverse (f := t) (Set.ext fun _ => bt.1.eq_iff : _ = {x}) (fun z _ => ht z)
  rw [LinearMap.comp_apply,← πH_subPull t tr.compl,
    (PureSupport.singleton hU (dim x)).subPull_theta R s tr, compactTrace_theta R hU dim]

end Absolute

namespace CompactPair

variable (p : CompactPair b j d) [Plots X] (dimX : PureDim X d)
  (hj : ∀ x, HolIsoAt j x)
include p dimX hj

theorem compactTrace_πH (a : relCohom R b (2*d)) :
    compactTrace R X d (πH R b _ a) = traceMap R b j d a := by
  have := p.compact
  refine DFunLike.congr_fun (p.traceMap_unique (compactTrace R X d ∘ₗ πH R b _) ?_) a
  intro x
  rw [LinearMap.comp_apply,p.πH_point R dimX x (hj x),compactTrace_theta R p.regular dimX]

lemma dualPair_pullH [SupportProducts] {i l : ℤ} (h : i+l=2*d)
    (a : cohom R X i) (v : relCohom R b l) :
    dualPair b j d h (pullH R j i a) v = compactTrace R X d (cupH h a (πH R b l v)) := by
  rw [dualPair_apply,p.supportCup_pullH,← πH_relCupRightH,p.compactTrace_πH dimX hj]

end CompactPair

variable (R) [CompactSpace U] (hU : BettiRegular U) (dim : PureDim U d)
include hU dim

theorem compactTrace_bijective [ConnectedSpace U] : Bijective (compactTrace R U d) := by
  have p := CompactPair.absolute hU dim
  apply (Bijective.of_comp_iff _ (πH_isEmpty R (subVal ∅) _)).mp
  have e : compactTrace R U d ∘ πH R (subVal ∅) _ = traceMap R (subVal ∅) (.id U) d :=
    funext (p.compactTrace_πH dim (fun _ => .id))
  rw [e]
  exact p.traceMap_bijective R

lemma cohom_subsingleton_high {i : ℤ} (hi : 2*d < i) : Subsingleton (cohom R U i) := by
  have := (CompactPair.absolute hU dim).subsingleton R hi
  exact (πH_isEmpty R (subVal ∅) _).2.subsingleton

end OAI.NumberTheory.Transcendence.Betti
