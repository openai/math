module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Complex.Tietze

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

/-- A bound transfers to *any* carrier, closed or not. -/
lemma Bound.restrict (h : A.Bound C s) (h' : A.Within t) : A.Bound C t := by
  refine ⟨h.nonneg,?_⟩
  intro f hf r hr b
  obtain rfl|rpos := hr.eq_or_lt
  · rw [within_iff_zero.mp h' hf (by simpa using b)] ; simp
  let g := fun x => (r / max r ‖f x‖) • f x
  have m x : 0 < max r ‖f x‖ := rpos.trans_le (le_max_left ..)
  have cg : Continuous g := (continuous_const.div (by fun_prop)
    (fun x => (m x).ne')).smul hf
  rw [h' hf cg (fun x hx => by simp [g,max_eq_left (b x hx),rpos.ne'])]
  refine h.le cg hr (fun x _ => ?_)
  dsimp only [g]
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr (m x).le), div_mul_eq_mul_div,
    div_le_iff₀ (m x)]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hr

section
variable [NormalSpace X]

lemma extend_test (hs : IsClosed s) {f : s → ℂ} (hf : Continuous f) :
    ∃ g : X → ℂ, Continuous g ∧ ∀ x : s, g x = f x := by
  obtain ⟨g,e⟩ := ContinuousMap.exists_restrict_eq hs ⟨f,hf⟩
  exact ⟨g,g.continuous,ContinuousMap.congr_fun e⟩

lemma Within.inter (h : A.Within s) (h' : A.Within t) (hs : IsClosed s) (ht : IsClosed t) :
    A.Within (s ∩ t) := by
  classical
  intro f g hf hg e
  let p x := if x ∈ s then f x else g x
  have ef : Set.EqOn p f s := fun _ hx => ite_eq_left hx
  have eg : Set.EqOn p g t := by
    intro x hx
    by_cases h : x ∈ s
    · exact (ef h).trans (e ⟨h,hx⟩)
    exact ite_eq_right h
  have cp : ContinuousOn p (s ∪ t) := (hf.continuousOn.congr ef).union_of_isClosed
    (hg.continuousOn.congr eg) hs ht
  obtain ⟨q,cq,eq⟩ := extend_test (hs.union ht) cp.domRestrict
  trans A q
  · exact h hf cq (fun x hx => ((eq ⟨x,Or.inl hx⟩).trans (ef hx)).symm)
  exact h' cq hg (fun x hx => (eq ⟨x,Or.inr hx⟩).trans (eg hx))

variable [T2Space X]

lemma Within.compact (h : A.Within s) (hs : IsClosed s) :
    ∃ t ⊆ s, IsCompact t ∧ A.Within t := by
  obtain ⟨t,ht,h'⟩ := A.exists_within
  exact ⟨_,Set.inter_subset_right,ht.inter_right hs,h'.inter h ht.isClosed hs⟩

end

def linear (A : Amp X) : C(X,ℂ) →ₗ[ℂ] ℂ where
  toFun f := A f
  map_add' f g := A.eval_add f.continuous g.continuous
  map_smul' c f := A.eval_left c f.continuous

lemma linear_apply (A : Amp X) (f : C(X,ℂ)) : A.linear f = A f := rfl

lemma Bound.representOn [CompactSpace Y] {p : Y → X}
    (h : A.Bound C (Set.range p)) (hp : Continuous p) :
    ∃ L : C(Y,ℂ) →L[ℂ] ℂ, ‖L‖ ≤ C ∧
      ∀ (f : X → ℂ) (hf : Continuous f),
        L ⟨fun y => f (p y),hf.comp hp⟩ = A f := by
  let F := (ContinuousMap.compCLM ℂ ℂ ⟨p,hp⟩).toLinearMap
  obtain ⟨r,e⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have er (u : F.range) (y : Y) : (r u) (p y) = u.val y :=
    ContinuousMap.congr_fun (congrArg Subtype.val (DFunLike.congr_fun e u)) y
  let M := A.linear.comp r
  have b (u : F.range) : ‖M u‖ ≤ C*‖u‖ := by
    refine h.le (r u).continuous (norm_nonneg _) ?_
    rintro _ ⟨y,rfl⟩
    rw [er]; exact u.val.norm_coe_le_norm y
  obtain ⟨L,eL,nL⟩ := exists_extension_norm_eq F.range (M.mkContinuous C b)
  refine ⟨L,nL.le.trans (M.mkContinuous_norm_le h.nonneg b),?_⟩
  intro f hf
  let u := F.rangeRestrict ⟨f,hf⟩
  refine (eL u).trans (h.within (r u).continuous hf ?_)
  rintro _ ⟨y,rfl⟩
  exact er u y

lemma Within.represent [CompactSpace s] (h : A.Within s) :
    ∃ L : C(s,ℂ) →L[ℂ] ℂ, ∀ (f : X → ℂ) (hf : Continuous f),
      L ⟨fun x => f x,hf.comp continuous_subtype_val⟩ = A f := by
  obtain ⟨C,_,_,b⟩ := A.bounded
  have b' : A.Bound C (Set.range (Subtype.val : s → X)) := by
    simpa using b.restrict h
  obtain ⟨L,_,e⟩ := b'.representOn continuous_subtype_val
  exact ⟨L,e⟩

lemma ofCLM [CompactSpace X] (L : C(X,ℂ) →L[ℂ] ℂ) :
    ∃ A : Amp X, A.Bound ‖L‖ Set.univ ∧
      ∀ (f : X → ℂ) (hf : Continuous f), A f = L ⟨f,hf⟩ := by
  classical
  let T (f : X → ℂ) := if h : Continuous f then L ⟨f,h⟩ else 0
  have b : Estimate T ‖L‖ Set.univ := by
    refine ⟨norm_nonneg _,?_⟩
    intro f hf r hr b
    unfold T; rw [dite_eq_left hf]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousMap.norm_le _ hr).mpr fun x => b x trivial) (norm_nonneg _))
  have adm : Admissible T := by
    refine ⟨?_,?_,_,_,isCompact_univ,b⟩
    · intro f g hf hg
      unfold T; rw [dite_eq_left (by fun_prop),dite_eq_left hf,dite_eq_left hg, ← map_add]; rfl
    · intro c f hf
      unfold T; rw [dite_eq_left (by fun_prop),dite_eq_left hf]
      exact map_smul L c ⟨f,hf⟩
  exact ⟨⟨T,adm,fun _ h => dite_eq_right h⟩,b,fun _ hf => dite_eq_left hf⟩

lemma Bound.lift {p : Y → X} {t : Set Y}
    (h : A.Bound C (p '' t)) (hp : Continuous p) (ht : IsCompact t) :
    ∃ B : Amp Y, B.Bound C t ∧ B.push p = A := by
  let q : t → X := fun y => p y
  have := isCompact_iff_compactSpace.mp ht
  have b : A.Bound C (Set.range q) :=
    h.mono le_rfl (by rintro _ ⟨y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩)
  obtain ⟨L,bL,e⟩ := b.representOn (hp.comp continuous_subtype_val)
  obtain ⟨B,bB,eB⟩ := ofCLM L
  refine ⟨B.push Subtype.val,(bB.push _).mono bL (by simp),?_⟩
  ext f hf
  rw [push_apply _ hp hf,push_apply _ continuous_subtype_val (by fun_prop),
    eB _ (by fun_prop)]
  exact e f hf

lemma Within.lift {p : Y → X} {t : Set Y}
    (h : A.Within (p '' t)) (hp : Continuous p) (ht : IsCompact t) :
    ∃ B : Amp Y, B.Within t ∧ B.push p = A := by
  obtain ⟨_,_,_,b⟩ := A.bounded
  obtain ⟨B,bB,e⟩ := (b.restrict h).lift hp ht
  exact ⟨B,bB.within,e⟩

lemma Within.lift_closed [NormalSpace X] [T2Space X] {p : Y → X}
    (h : A.Within (Set.range p)) (hp : IsClosedEmbedding p) :
    ∃ B : Amp Y, B.push p = A := by
  obtain ⟨s,hs,cs,h⟩ := h.compact hp.isClosed_range
  rw [← Set.image_preimage_eq_of_subset hs] at h
  obtain ⟨B,_,e⟩ := h.lift hp.continuous (hp.isCompact_preimage cs)
  exact ⟨B,e⟩

lemma eq_of_test [NormalSpace X] [T2Space X] {x y : X}
    (h : ∀ f : X → ℂ, Continuous f → f x = f y) : x = y := by
  by_contra ne
  obtain ⟨f,e,e',_⟩ := exists_continuous_zero_one_of_isClosed
    (s := {x}) (t := {y}) isClosed_singleton isClosed_singleton (by simp [ne])
  have a : f x = 0 := e rfl
  have b : f y = 1 := e' rfl
  have := h (fun x => (f x : ℂ)) (by fun_prop)
  simp [a,b] at this

lemma push_injective [NormalSpace Y] [T2Space Y] {p : X → Y}
    (hp : Continuous p) (inj : Function.Injective p) : Function.Injective (push p) := by
  intro A B e
  have T : Tests (fun f : X → ℂ => ∃ g, Continuous g ∧ f = fun x => g (p x)) := by
    constructor
    · rintro _ ⟨_,_,rfl⟩; fun_prop
    · exact ⟨_,continuous_const,rfl⟩
    · rintro _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩; exact ⟨_,hf.mul hg,rfl⟩
    · rintro _ ⟨_,hf,rfl⟩; exact ⟨_,hf.star,rfl⟩
  apply T.ext_amp
  · intro x y h
    exact inj (eq_of_test fun _ hg => h _ ⟨_,hg,rfl⟩)
  rintro _ ⟨_,hg,rfl⟩
  rw [← push_apply _ hp hg,e,push_apply _ hp hg]

end OAI.NumberTheory.RankCircuits.LT.Amp
