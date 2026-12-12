module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Connected.PathConnected

/-! # Extension of partial sections -/

@[expose] public section

open Set Topology

namespace OAI.NumberTheory.Transcendence

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Across every map from a normal space with image in s, any lift
defined on a closed subset extends. -/
def SoftMap (f : Y → X) (s : Set X := univ) : Prop :=
  ∀ ⦃T : Type⦄ [TopologicalSpace T] [NormalSpace T]
    (x : C(T,X)), (∀ t, x t ∈ s) →
    ∀ {K : Set T}, IsClosed K →
      ∀ (y : C(K,Y)), (∀ t, f (y t) = x t.val) →
        ∃ z : C(T,Y), (∀ t, f (z t) = x t) ∧ ∀ t : K, z t = y t

namespace SoftMap

variable {T : Type} [TopologicalSpace T] [NormalSpace T]
variable {f : Y → X} {s r : Set X}

lemma lift (h : SoftMap f s) (x : C(T,X)) (hx : ∀ t, x t ∈ s) :
    ∃ z : C(T,Y), ∀ t, f (z t) = x t := by
  obtain ⟨z,hz,-⟩ := h x hx isClosed_empty ⟨isEmptyElim,continuous_of_const <| by simp⟩
    isEmptyElim
  exact ⟨z,hz⟩

lemma section_exists (h : SoftMap f) [NormalSpace X] :
    ∃ z : C(X,Y), ∀ x, f (z x) = x :=
  h.lift (.id _) (fun _ => trivial)

lemma empty (f : Y → X) : SoftMap f ∅ := by
  intro T _ _ x hx K _ y _
  have : IsEmpty T := ⟨hx⟩
  exact ⟨⟨isEmptyElim,continuous_of_discreteTopology⟩, isEmptyElim, isEmptyElim⟩

open unitInterval in
lemma pathConnectedSpace (h : SoftMap f) [PathConnectedSpace X] :
    PathConnectedSpace Y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨z,_⟩ := h.lift (.const Unit x) (fun _ => trivial)
  refine ⟨⟨z ()⟩, fun a b => ?_⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined (f a) (f b)
  classical
  let K : Set I := {0,1}
  have hK : K.Finite := by simp [K]
  have := hK.to_subtype
  let y : C(K,Y) := ⟨fun t => if t.val = 0 then a else b, continuous_of_discreteTopology⟩
  have hy : ∀ t, f (y t) = p t := by
    rintro ⟨t,ht⟩
    rcases show t=0 ∨ t=1 from ht with rfl|rfl <;> simp [y]
  obtain ⟨q,-,e⟩ := h p.toContinuousMap (fun _ => trivial)
    hK.isClosed y hy
  exact ⟨⟨q, by simpa [y] using e ⟨0,by simp [K]⟩,
    by simpa [y] using e ⟨1,by simp [K]⟩⟩⟩

/-- Extend a lift over K to M, when the new part lies over s. -/
lemma enlarge (h : SoftMap f s) (x : C(T,X)) {K L M : Set T}
    (hK : IsClosed K) (hL : IsClosed L) (hx : ∀ t ∈ L, x t ∈ s)
    (y : C(K,Y)) (hy : ∀ t, f (y t) = x t.val)
    (cov : M ⊆ K ∪ L) :
    ∃ z : C(M,Y), (∀ t, f (z t) = x t.val) ∧ ∀ t (ht : t.val ∈ K), z t = y ⟨t.val,ht⟩ := by
  classical
  have := hL.isClosedEmbedding_subtypeVal.normalSpace
  let u : C((Subtype.val : L → T) ⁻¹' K,Y) :=
    ⟨fun t => y ⟨_, t.property⟩, y.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨v,hv,e⟩ := h (x.restrict L) (fun t => hx _ t.property)
    (hK.preimage continuous_subtype_val) u (fun t => hy ⟨_, t.property⟩)
  let w (t : M) : Y :=
    if ht : t.val ∈ K then y ⟨_,ht⟩ else v ⟨_,(cov t.property).resolve_left ht⟩
  have wk (t : M) (ht : t.val ∈ K) : w t = y ⟨_,ht⟩ := dite_eq_left ht
  have wl (t : M) (ht : t.val ∈ L) : w t = v ⟨_,ht⟩ := by
    by_cases hm : t.val ∈ K
    · exact (wk t hm).trans (e ⟨⟨_,ht⟩,hm⟩).symm
    · exact dite_eq_right hm
  have cw : Continuous w := by
    apply continuousOn_univ.mp
    refine (ContinuousOn.union_of_isClosed ?_ ?_ (hK.preimage continuous_subtype_val)
      (hL.preimage continuous_subtype_val)).mono fun t _ => cov t.property
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact (y.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).congr
        (fun t => (wk t.val t.property).symm)
    · refine continuousOn_iff_continuous_domRestrict.mpr ?_
      exact (v.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).congr
        (fun t => (wl t.val t.property).symm)
  refine ⟨⟨w,cw⟩,fun t => ?_,wk⟩
  change f (w t) = _
  rcases cov t.property with ht|ht
  · rw [wk t ht, hy]
  · rw [wl t ht, hv]
    rfl

lemma union (hs : SoftMap f s) (hr : SoftMap f r) (os : IsOpen s) (or' : IsOpen r) :
    SoftMap f (s ∪ r) := by
  intro T _ _ x hx K hK y hy
  obtain ⟨U,hU,ur,us⟩ := normal_exists_closure_subset
    (or'.preimage x.continuous).isClosed_compl (os.preimage x.continuous)
    (fun t ht => (hx t).resolve_right ht)
  obtain ⟨v,hv,e⟩ := hs.enlarge x hK isClosed_closure (fun _ ht => us ht) y hy (Subset.refl _)
  obtain ⟨w,hw,e'⟩ := hr.enlarge x (hK.union isClosed_closure) hU.isClosed_compl
    (fun _ ht => by_contra fun h => ht (ur h)) v hv
    (M := univ) (fun t _ => (em (t ∈ U)).imp_left (fun h => Or.inr (subset_closure h)))
  exact ⟨⟨fun t => w ⟨t,trivial⟩, by fun_prop⟩,
    fun t => hw ⟨_,trivial⟩,
    fun t => (e' ⟨_,trivial⟩ (Or.inl t.property)).trans (e _ t.property)⟩

lemma mono (hs : SoftMap f s) (h : r ⊆ s) : SoftMap f r := by
  intro _ _ _ x hx
  exact hs x (fun t => h (hx t))

variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']

lemma of_open_chart {i : X' → X} {j : Y' → Y} {f' : Y' → X'} (h : SoftMap f')
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (e : ∀ y, f (j y) = i (f' y)) (cov : f ⁻¹' range i ⊆ range j) :
    SoftMap f (range i) := by
  intro T _ _ x hx K hK y hy
  choose x' hx' using hx
  choose y' hy' using fun t : K => cov (show f (y t) ∈ range i by rw [hy]; exact ⟨_,hx' _⟩)
  have cx : Continuous x' :=
    hi.continuous_iff.mpr (x.continuous.congr fun t => (hx' t).symm)
  have cy : Continuous y' :=
    hj.continuous_iff.mpr (y.continuous.congr fun t => (hy' t).symm)
  obtain ⟨z,hz,eq⟩ := h ⟨x',cx⟩ (fun _ => trivial) hK ⟨y',cy⟩ (by
    intro t
    change f' (y' t) = x' _
    apply hi.injective
    rw [← e, hx', hy', hy])
  exact ⟨⟨j ∘ z,hj.continuous.comp z.continuous⟩,
    fun t => (e _).trans ((congrArg i (hz t)).trans (hx' t)),
    fun t => (congrArg j (eq t)).trans (hy' t)⟩

lemma restrict (h : SoftMap f) {p : X → Prop} {q : Y → Prop}
    (e : ∀ y, q y ↔ p (f y)) :
    SoftMap (fun y : Subtype q => (⟨f y.val, (e _).mp y.property⟩ : Subtype p)) := by
  intro T _ _ x _ K hK y hy
  obtain ⟨z,hz,eq⟩ := h ⟨_,continuous_subtype_val.comp x.continuous⟩ (fun _ => trivial)
    hK ⟨_,continuous_subtype_val.comp y.continuous⟩ (fun t => congrArg Subtype.val (hy t))
  have hq (t) : q (z t) := by rw [e, hz]; exact (x t).property
  exact ⟨⟨_,z.continuous.subtype_mk hq⟩,
    fun t => Subtype.ext (hz t), fun t => Subtype.ext (eq t)⟩

lemma of_prod [TietzeExtension.{0} X'] (e : Y ≃ₜ X × X') (hf : ∀ y, (e y).1 = f y) :
    SoftMap f := by
  intro T _ _ x _ K hK y hy
  obtain ⟨u,hu⟩ := ContinuousMap.exists_restrict_eq hK
    ⟨_, (e.continuous.comp y.continuous).snd⟩
  refine ⟨⟨_,e.symm.continuous.comp (x.continuous.prodMk u.continuous)⟩,
    fun t => ?_, fun t => ?_⟩
  · change f (e.symm _) = _
    rw [← hf, e.apply_symm_apply]
  · exact e.symm_apply_eq.mpr (Prod.ext ((hf _).trans (hy t)).symm (DFunLike.congr_fun hu t))

end SoftMap
end OAI.NumberTheory.Transcendence
