module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Trace

/-!
# Diagonal class

`CompactPair.graphClass` lifts the appropriately-supported diagonal
class to (open × total space). Forgetting to (open × pair) gives
`diagonalClass`.
-/

@[expose] public section
noncomputable section

open Set Topology Function

namespace OAI.NumberTheory.Transcendence.Betti

open Analytic

namespace CompactPair

variable {X D U : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [Plots U] {b : C(D, X)} {j : C(U, X)} {d : ℕ}
  (p : CompactPair b j d) (R : Type) [CommRing R]
include p

local notation "I" => ContinuousMap.id U

lemma graph_avoid : range ((I).prodMap b) ⊆ (graphSet j)ᶜ := by
  rintro _ ⟨⟨x,a⟩,rfl⟩ h
  exact p.avoid_point x (mem_range_self a) h.symm

lemma graph_near : NearSupp (graphSet j)ᶜ ((I).prodMap j) := by
  have := p.regular.t2
  refine ⟨(isClosed_eq (j.continuous.comp continuous_fst) continuous_snd).isOpen_compl,
    IsOpenEmbedding.id.prodMap p.openEmbedding,?_⟩
  rw [compl_compl]
  rintro ⟨x,y⟩ (h : j x = y)
  exact ⟨(x,x),Prod.ext rfl h⟩

lemma graph_preimage : (I).prodMap j ⁻¹' (graphSet j)ᶜ = (diagonal U)ᶜ :=
  Set.ext fun _ => not_congr p.openEmbedding.injective.eq_iff

lemma graph_mapsTo : MapsTo ((I).prodMap j) (diagonal U)ᶜ (graphSet j)ᶜ :=
  fun _ hx => p.graph_preimage.ge hx

def graphClass (p : CompactPair b j d) : subH R (graphSet j)ᶜ (2*d) :=
  ((p.graph_near.bijective_of_eq R p.graph_preimage _).2 (theta R d (diagonal U))).choose

lemma subPull_graphClass :
    subPull R _ p.graph_mapsTo _ (p.graphClass R) = theta R d (diagonal U) :=
  ((p.graph_near.bijective_of_eq R p.graph_preimage _).2 (theta R d (diagonal U))).choose_spec

variable {R} in
lemma graphClass_unique {a : subH R (graphSet j)ᶜ (2*d)}
    (h : subPull R _ p.graph_mapsTo _ a = theta R d (diagonal U)) :
    a = p.graphClass R :=
  (p.graph_near.bijective_of_eq R p.graph_preimage _).1 (h.trans (p.subPull_graphClass R).symm)

lemma isDiagonalClass_iff (z : relCohom R ((I).prodMap b) (2*d)) :
    IsDiagonalClass b j d z ↔ fromSub R _ p.graph_avoid _ (p.graphClass R) = z := by
  constructor
  · rintro ⟨_,_,a,h,rfl⟩
    rw [p.graphClass_unique h]
  · exact fun h => ⟨_,_,_,p.subPull_graphClass R,h⟩

lemma isDiagonalClass : IsDiagonalClass b j d (diagonalClass R b j d) :=
  Classical.epsilon_spec ⟨_, (p.isDiagonalClass_iff R _).mpr rfl⟩

lemma fromSub_graphClass :
    fromSub R _ p.graph_avoid _ (p.graphClass R) = diagonalClass R b j d :=
  (p.isDiagonalClass_iff R _).mp (p.isDiagonalClass R)

variable {R} in
lemma eq_diagonalClass (z : relCohom R ((I).prodMap b) (2*d))
    (h : IsDiagonalClass b j d z) :
    z = diagonalClass R b j d :=
  ((p.isDiagonalClass_iff R z).mp h).symm.trans (p.fromSub_graphClass R)

lemma pullH_πH_diagonalClass :
    pullH R ((I).prodMap j) _ (πH R _ _ (diagonalClass R b j d)) =
      πH R _ _ (theta R d (diagonal U)) := by
  rw [← p.fromSub_graphClass R,πH_fromSub,← πH_subPull _ p.graph_mapsTo,p.subPull_graphClass R]

lemma pure_diagonal : PureSupport d (diagonal U) :=
  .diagonal p.regular_open p.dim

variable [ThetaPurity]

section
variable {R} {A : Type} [CommRing A]

lemma relPostH_graphClass (σ : R →+* A) :
    relPostH _ σ.toSemilinearMap _ (p.graphClass R) = p.graphClass A :=
  p.graphClass_unique (by
    rw [← relPostH_subPull,p.subPull_graphClass R,p.pure_diagonal.relPostH_theta])

lemma relPostH_diagonalClass (σ : R →+* A) :
    relPostH _ σ.toSemilinearMap _ (diagonalClass R b j d) = diagonalClass A b j d := by
  rw [← p.fromSub_graphClass R,relPostH_fromSub,p.relPostH_graphClass,p.fromSub_graphClass A]

end

section Ambient

variable [Plots X] (dimX : PureDim X d) (hj : ∀ x, HolIsoAt j x)
include dimX hj

lemma subPull_theta_diagonal :
    subPull R (j.prodMap (.id X))
        (show MapsTo _ (graphSet j)ᶜ (diagonal X)ᶜ from fun _ h => h) _ (theta R d (diagonal X)) =
      p.graphClass R := by
  apply p.graphClass_unique
  rw [subPull_comp_apply]
  have s := PureSupport.diagonal p.regular dimX
  exact p.pure_diagonal.subPull_theta R s (s.normal.transverse (f := j.prodMap j)
    (Set.ext fun _ => p.openEmbedding.injective.eq_iff)
    (fun z _ => (hj z.1).prodMap (hj z.2)))

set_option backward.isDefEq.respectTransparency false in
lemma relPullH_theta_diagonal
    (r : C(U × D, ↥((diagonal X)ᶜ)))
    (e : (j.prodMap (.id X)).comp ((I).prodMap b) = (subVal _).comp r) :
    relPullH R _ _ _ _ e _ (theta R d (diagonal X)) = diagonalClass R b j d := by
  rw [← p.fromSub_graphClass R,← p.subPull_theta_diagonal R dimX hj,
    subPull_def,fromSub,relPullH_comp_apply]
  congr
  exact ContinuousMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x).symm

end Ambient

set_option backward.isDefEq.respectTransparency false in
lemma diagonalClass_fiber (x : U) :
    relPullH R b ((I).prodMap b) ((ContinuousMap.const X x).prodMk (.id X))
      ((ContinuousMap.const D x).prodMk (.id D)) rfl _ (diagonalClass R b j d) =
      p.point R x := by
  have m : MapsTo ((ContinuousMap.const X x).prodMk (.id X)) {j x}ᶜ (graphSet j)ᶜ :=
    fun _ hx e => hx (Eq.symm e)
  rw [← p.fromSub_graphClass R,relPullH_fromSub _ (p.avoid_point x) _ _ _ _ _ m,point]
  refine congrArg _ (p.localPoint_unique x ?_)
  rw [subPull_comp_apply]
  have t := Transverse.to_diagonal (p.dim x)
  refine (subPull_comp_apply R _ t.compl _ p.graph_mapsTo _).symm.trans ?_
  rw [p.subPull_graphClass R,(p.pure_singleton x).subPull_theta R p.pure_diagonal t]

end CompactPair
end OAI.NumberTheory.Transcendence.Betti
