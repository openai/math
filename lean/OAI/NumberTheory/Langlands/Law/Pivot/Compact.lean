module

public import OAI.NumberTheory.Langlands.Law.Field

/-!
# Compactness of stable scores
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Pivot

open scoped Ac Topology
open Filter

variable {C A : Ac.{0}} [Serre.Available.{0}] [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
variable {F G : AF C A} {I : Type} {p : Pivot F G → ℝ}

theorem Candidate.reindex {J : Type} {U : UFrame I} {V : UFrame J} {X : Step U A}
    (a : Candidate p (via U X)) (w : len _ X = 1) (r : V.Reindex U) :
    ∃ W : Step V A, len _ W = 1 ∧ Candidate p (via V W) := by
  refine ⟨r.ranked _ X,((r.ranked_scales _).len_eq X).trans w,?_⟩
  rw [via,← r.rankedDiag_seq A]
  exact (a.post (r.ranked_scales _)).iso (amp.post _ _ (r.rankedT _)).symm

/-- All scores come from actual intertwiners in various steps.
An entire family can be positioned in one larger step. -/
theorem together (q : I → Pivot F G → ℝ) (h : ∀ i, q i ∈ fieldSet F G) :
    ∃ (J : Type) (V : UFrame J), ∀ i, ∃ W : Step V A, len _ W = 1 ∧ Candidate (q i) (via V W) := by
  choose K U X t w e using h
  let f := Filter.pi (fun i => (U i).f)
  let V : UFrame (∀ i, K i) := ⟨Ultrafilter.of f⟩
  refine ⟨_,V,fun i => ?_⟩
  have v : Tendsto id V.f f := tendsto_id'.mpr (Ultrafilter.of_le f)
  let r : V.Reindex (U i) := ⟨fun j => j i,tendsto_pi.mp v i⟩
  have a : Candidate (q i) (via (U i) (X i)) := ⟨t i,e i⟩
  exact a.reindex (w i) r

private theorem limit_aux (Q : UFrame I)
    {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    (j : AF A B) (hj : HoldsField j) (q : I → Pivot F G → ℝ)
    (r : ∀ i, ∃ W : B, len _ W = 1 ∧ Candidate (q i) (amp j W))
    (lim : Tendsto q Q.f (𝓝 p)) :
    p ∈ fieldSet F G := by
  choose W w s using r
  choose t e using s
  let P := Q.ranked (fun _ => B)
  let X := P.obj W ⟨1,Eventually.of_forall (fun i => (w i).le)⟩
  have m : len _ X = 1 := tendsto_nhds_unique (Q.ranked_transfers _ X)
    (tendsto_const_nhds.congr (fun i => (w i).symm))
  let k : AF A P.cat := j.seq (via Q X)
  have map {x y} (f : Mor x y) :
      k.map f = P.map (k x) (k y) (fun i => (amp j (W i)).map f) := by
    change (Q.rankedDiag _).map (j.map f) ▷ₐ X = _
    rw [Q.rankedDiag_map,← P.map_aid,← P.map_tensor]
    rfl
  let z : AT (F.seq k) (G.seq k) := {
    app := fun x => P.map (k (F x)) (k (G x)) (fun i => (t i).app x)
    natural := fun f => by
      rw [AF.seq_map F,AF.seq_map G,map,map]
      erw [← P.map_seq,← P.map_seq]
      exact P.map_congr _ _ (fun i => (t i).natural f)
  }
  have eq : p = fun v => points z (v.map k) := by
    funext v
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp lim v)
    change Tendsto _ _ (𝓝 ((len _).rk (k.map v.src ≫ₐ P.map _ _ _ ≫ₐ k.map v.dst)))
    rw [map,map,← P.map_seq,← P.map_seq]
    have ht := (Q.ranked_transfers (fun _ => B)).rk (k v.l) (k v.r)
      (fun i => (v.map (amp j (W i))).block (t i))
    exact ht.congr (fun i => (congrFun (e i) v).symm)
  rw [eq]
  exact (hj.seq (holdsField_via m)) F G _ (field_now z)

theorem field_limit (Q : UFrame I) (q : I → Pivot F G → ℝ) (h : ∀ i, q i ∈ fieldSet F G)
    (lim : Tendsto q Q.f (𝓝 p)) : p ∈ fieldSet F G := by
  obtain ⟨J,V,r⟩ := together q h
  exact limit_aux Q _ (holdsField_step V) q r lim

theorem field_closed (F G : AF C A) : IsClosed (fieldSet F G) := by
  classical
  apply isClosed_of_closure_subset
  intro p h
  obtain ⟨u,x,r⟩ := mem_closure_iff_ultrafilter.mp h
  obtain ⟨q,k⟩ := field_nonempty F G
  apply field_limit ⟨u⟩ (fun z => if z ∈ fieldSet F G then z else q)
  · intro z
    split <;> assumption
  · exact (tendsto_id'.mpr r).congr' (Eventually.mono x fun z hz => (ite_eq_left hz).symm)

theorem field_bounds (h : p ∈ fieldSet F G) (v : Pivot F G) :
    p v ∈ Set.Icc 0 (len A v.r) := by
  obtain ⟨_,U,W,t,w,rfl⟩ := h
  constructor
  · exact (len _).nonneg _
  · exact (Length.rk_le_tgt ..).trans ((via_scales w).len_eq _).le

theorem field_compact (F G : AF C A) : IsCompact (fieldSet F G) := by
  have h : IsCompact {p : Pivot F G → ℝ | ∀ v : Pivot F G, p v ∈ Set.Icc 0 (len A v.r)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  exact h.of_isClosed_subset (field_closed F G) (fun _ hp => field_bounds hp)

end OAI.NumberTheory.Langlands.Law.Pivot
