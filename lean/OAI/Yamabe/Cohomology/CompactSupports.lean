module

public import OAI.Yamabe.Cohomology.AlexanderSpanier
public import Mathlib.Topology.Separation.Regular
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace OAI

/-!
# Alexander–Spanier cochains with supports

* `compactSupport a`: a cochain has compact support.
* `Ac.within s`: subspace of compactly supported cochains supported in `s`.
* `A.indicator s`: the degree zero cochain of the indicator function.
* `A.push f`: pushforward along open embeddings by extension by zero. Its value is
  meaningful if the image of the support is closed and the target is normal
  (e.g., compact support and metrizable target).

For convenience, like the other cochain operations here these are defined on the
full complex `A X`, all degrees simultaneously. This lets us work locally and
compose naturally with other operations/preimages etc. even when some intermediate
cochains don't have compact support.
-/

public section
noncomputable section

open Set Filter Topology

namespace Yamabe.Cohomology.AlexanderSpanier

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem supp_mul_left (a b : cochainComplex X) : supp (a * b) ⊆ supp a :=
  (supp_mul a b).trans inter_subset_left

theorem supp_mul_right (a b : cochainComplex X) : supp (a * b) ⊆ supp b :=
  (supp_mul a b).trans inter_subset_right

/-- If the first factor coincides near the support of the second,
you get equal cup products. -/
theorem cochainComplex.mul_congr_left {a a' b : cochainComplex X} (h : ∀ x ∈ supp b, GermEq x a a') :
    a * b = a' * b := by
  rw [← sub_eq_zero, ← sub_mul, ← supp_eq_empty]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hn,hb⟩ := supp_mul (a-a') b hx
  exact notMem_supp.mpr (GermEq.sub_zero.mpr (h x hb)) hn

/-- If the second factor coincides near the support of the first,
you get equal cup products. -/
theorem cochainComplex.mul_congr_right {a b b' : cochainComplex X} (h : ∀ x ∈ supp a, GermEq x b b') :
    a * b = a * b' := by
  rw [← sub_eq_zero, ← mul_sub, ← supp_eq_empty]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨ha,hn⟩ := supp_mul a (b-b') hx
  exact notMem_supp.mpr (GermEq.sub_zero.mpr (h x ha)) hn

/-- Having compact support. -/
@[expose] def compactSupport (a : cochainComplex X) : Prop := IsCompact (supp a)

namespace compactSupport

variable {a b : cochainComplex X}

theorem isCompact (ha : compactSupport a) : IsCompact (supp a) := ha

theorem of_subset {K : Set X} (hk : IsCompact K) (h : supp a ⊆ K) :
    compactSupport a :=
  hk.of_isClosed_subset (isClosed_supp a) h

theorem of_compactSpace [CompactSpace X] (a : cochainComplex X) : compactSupport a :=
  (isClosed_supp a).isCompact

@[simp] theorem zero : compactSupport (0 : cochainComplex X) := by simp [compactSupport]

theorem add (ha : compactSupport a) (hb : compactSupport b) : compactSupport (a+b) :=
  of_subset (ha.isCompact.union hb) (supp_add ..)

theorem sub (ha : compactSupport a) (hb : compactSupport b) : compactSupport (a-b) :=
  of_subset (ha.isCompact.union hb) (supp_sub ..)

theorem neg (ha : compactSupport a) : compactSupport (-a) :=
  of_subset ha (supp_neg _).subset

theorem smul (ha : compactSupport a) (q : ℚ) : compactSupport (q • a) :=
  of_subset ha (supp_smul ..)

theorem mul_right (ha : compactSupport a) (b : cochainComplex X) : compactSupport (a * b) :=
  of_subset ha (supp_mul_left ..)

theorem mul_left (ha : compactSupport a) (b : cochainComplex X) : compactSupport (b * a) :=
  of_subset ha (supp_mul_right ..)

theorem p (ha : compactSupport a) (n : ℤ) : compactSupport ((cochainComplex X).p n a) :=
  of_subset ha (supp_p ..)

theorem σ (ha : compactSupport a) : compactSupport (cochainComplex.σ a) :=
  of_subset ha (supp_σ _).subset

theorem d (ha : compactSupport a) : compactSupport ((cochainComplex X).d a) :=
  of_subset ha (supp_d _)

theorem closed [T2Space Y] (ha : compactSupport a) (f : C(X,Y)) :
    IsClosed (f '' supp a) :=
  (ha.isCompact.image f.continuous).isClosed

end compactSupport

/-- Cochains supported within a set. -/
@[expose] def cochainComplex.supported (s : Set X) : Submodule ℚ (cochainComplex X) where
  carrier := {a | supp a ⊆ s}
  add_mem' ha hb := (supp_add ..).trans (union_subset ha hb)
  smul_mem' _ _ ha := (supp_smul ..).trans ha
  zero_mem' := by simp

theorem cochainComplex.mem_supported {a : cochainComplex X} {s : Set X} :
    a ∈ cochainComplex.supported s ↔ supp a ⊆ s := Iff.rfl

namespace Ac

variable {a : cochainComplex X} {s t : Set X}

/-- Compactly supported cochains supported within a set. -/
@[expose] def within (s : Set X) : Submodule ℚ (cochainComplex X) where
  carrier := {a | compactSupport a ∧ supp a ⊆ s}
  add_mem' ha hb := ⟨ha.1.add hb.1, (supp_add ..).trans (union_subset ha.2 hb.2)⟩
  smul_mem' _ _ ha := ⟨ha.1.smul _, (supp_smul ..).trans ha.2⟩
  zero_mem' := by simp

theorem mem_within :
    a ∈ within s ↔ compactSupport a ∧ supp a ⊆ s := Iff.rfl

theorem mono (h : s ⊆ t) : within s ≤ within t := fun _ ha =>
  ⟨ha.1, ha.2.trans h⟩

theorem d_mem (ha : a ∈ within s) : (cochainComplex X).d a ∈ within s :=
  ⟨ha.1.d, (supp_d _).trans ha.2⟩

theorem p_mem (ha : a ∈ within s) (n : ℤ) : (cochainComplex X).p n a ∈ within s :=
  ⟨ha.1.p _, (supp_p ..).trans ha.2⟩

@[simp] theorem mem_within_univ :
    a ∈ within univ ↔ compactSupport a := by simp [mem_within]

theorem within_inter (s t : Set X) :
    within (s ∩ t) = within s ⊓ within t := by
  ext a
  rw [Submodule.mem_inf, mem_within, mem_within, mem_within, subset_inter_iff]
  tauto

theorem within_empty : within (∅ : Set X) = ⊥ := by
  apply le_bot_iff.mp
  intro _ ha
  rw [Submodule.mem_bot]
  exact (supp_eq_empty.mp (subset_empty_iff.mp ha.2))

end Ac

namespace cochainComplex

/-- Degree zero cochain of the indicator. -/
def indicator (s : Set X) : cochainComplex X := embed (s.indicator 1)

@[simp] theorem point_indicator (s : Set X) : point (indicator s) = s.indicator 1 := by
  simp [indicator]

@[simp] theorem is_indicator (s : Set X) : (cochainComplex X).HasDegree 0 (indicator s) :=
  is_embed _

theorem pull_indicator (f : C(Y,X)) (s : Set X) :
    pull f (indicator s) = indicator (f ⁻¹' s) := by
  rw [indicator, pull_embed, indicator]
  congr 1

theorem near_indicator {s : Set X} {x : X} (hs : s ∈ 𝓝 x) :
    GermEq x (indicator s) 1 := by
  rw [indicator, ← map_one embed, near_embed]
  filter_upwards [hs] with y hy
  exact Set.indicator_of_mem hy _

theorem indicator_compl (s : Set X) :
    indicator sᶜ = 1 - indicator s := by
  rw [indicator, indicator, ← map_one embed, ← map_sub]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

end cochainComplex

@[simp] theorem supp_indicator (s : Set X) :
    supp (cochainComplex.indicator s) = closure s := by
  rw [cochainComplex.indicator, supp_embed]
  congr 1
  ext x
  by_cases h : x ∈ s <;> simp [Function.mem_support, h]

variable {f : C(X,Y)} {a : cochainComplex X} {b : cochainComplex Y}

theorem image_supp_pull (hf : IsOpenMap f) (hb : supp b ⊆ range f) :
    f '' supp (cochainComplex.pull f b) = supp b := by
  rw [supp_pull_of_open hf, image_preimage_eq_of_subset hb]

theorem compactSupport.pull_open (hb : compactSupport b) (hf : IsOpenEmbedding f)
    (hs : supp b ⊆ range f) :
    compactSupport (cochainComplex.pull f b) := by
  rw [compactSupport, hf.isEmbedding.isInducing.isCompact_iff, image_supp_pull hf.isOpenMap hs]
  exact hb

namespace cochainComplex

/-- Extension by zero along an open embedding, for cochains whose support
has closed image (normal target space). -/
def push (f : C(X,Y)) : cochainComplex X →ₗ[ℚ] cochainComplex Y :=
  (supported (range f)).subtype ∘ₗ
    ((pull f).toLinearMap ∘ₗ (supported (range f)).subtype).leftInverse

theorem supp_push_subset (f : C(X,Y)) (a : cochainComplex X) :
    supp (push f a) ⊆ range f := by
  rw [push, LinearMap.comp_apply]
  exact (show ∀ y : supported (range f), supp (y : cochainComplex Y) ⊆ range f from fun y => y.property) _

theorem push_pull (hf : IsOpenEmbedding f) (hb : supp b ⊆ range f) :
    push f (pull f b) = b := by
  let S := supported (range f)
  let L := (pull f).toLinearMap ∘ₗ S.subtype
  have hk : LinearMap.ker L = ⊥ := by
    apply le_bot_iff.mp
    intro c hc
    have hc' : pull f c = 0 := hc
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply supp_eq_empty.mp
    rw [← image_supp_pull hf.isOpenMap c.property, hc', supp_zero, image_empty]
  exact congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj hk ⟨b,hb⟩)

variable [NormalSpace Y]

theorem pull_push (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) :
    pull f (push f a) = a := by
  obtain ⟨s,hs,hsub,hcl⟩ := normal_exists_closure_subset ha hf.isOpen_range
    (image_subset_range ..)
  obtain ⟨t,ht⟩ := pull_surjective f hf.injective a
  let b := indicator s * t
  have hb : supp b ⊆ range f := by
    apply (supp_mul_left _ _).trans
    rw [supp_indicator]
    exact hcl
  have he : pull f b = a := by
    rw [map_mul, ht]
    refine Eq.trans (mul_congr_left ?_) (one_mul _)
    intro x hx
    rw [← map_one (pull f)]
    exact (near_indicator (hs.mem_nhds (hsub (mem_image_of_mem f hx)))).pull
  rw [← he, push_pull hf hb]

theorem d_push (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) :
    (cochainComplex Y).d (push f a) = push f ((cochainComplex X).d a) := by
  have h := push_pull hf ((supp_d _).trans (supp_push_subset f a))
  rw [← d_pull, pull_push hf ha] at h
  exact h.symm

theorem p_push (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) (n : ℤ) :
    (cochainComplex Y).p n (push f a) = push f ((cochainComplex X).p n a) := by
  have h := push_pull hf ((supp_p n _).trans (supp_push_subset f a))
  rw [← p_pull, pull_push hf ha] at h
  exact h.symm

theorem σ_push (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) :
    σ (push f a) = push f (σ a) := by
  have h := push_pull hf ((supp_σ _).subset.trans (supp_push_subset f a))
  rw [← σ_pull, pull_push hf ha] at h
  exact h.symm

/-- Projection formula, ambient factor on the right. -/
theorem push_mul (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) (b : cochainComplex Y) :
    push f a * b = push f (a * pull f b) := by
  have h := push_pull hf ((supp_mul_left _ b).trans (supp_push_subset f a))
  rw [map_mul, pull_push hf ha] at h
  exact h.symm

/-- Projection formula, ambient factor on the left. -/
theorem mul_push (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) (b : cochainComplex Y) :
    b * push f a = push f (pull f b * a) := by
  have h := push_pull hf ((supp_mul_right b _).trans (supp_push_subset f a))
  rw [map_mul, pull_push hf ha] at h
  exact h.symm

end cochainComplex

section

variable [NormalSpace Y]

theorem supp_push (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) :
    supp (cochainComplex.push f a) = f '' supp a := by
  rw [← image_supp_pull hf.isOpenMap (cochainComplex.supp_push_subset f a), cochainComplex.pull_push hf ha]

theorem RationalComplex.HasDegree.A_push {n : ℤ} (hp : (cochainComplex X).HasDegree n a)
    (hf : IsOpenEmbedding f) (ha : IsClosed (f '' supp a)) :
    (cochainComplex Y).HasDegree n (cochainComplex.push f a) := by
  rw [RationalComplex.HasDegree, cochainComplex.p_push hf ha, hp.eq]

theorem compactSupport.push [T2Space Y] (ha : compactSupport a) (hf : IsOpenEmbedding f) :
    compactSupport (cochainComplex.push f a) := by
  rw [compactSupport, supp_push hf (ha.closed f)]
  exact ha.isCompact.image f.continuous

end

namespace cochainComplex

variable {Z : Type*} [TopologicalSpace Z]

@[simp] theorem push_id (a : cochainComplex X) : push (.id X) a = a := by
  simpa only [pull_id] using
    push_pull (f := .id X) (b := a) IsOpenEmbedding.id (by simp)

theorem push_comp [NormalSpace Z] {g : C(Y,Z)}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (ha : IsClosed (g.comp f '' supp a)) :
    push (g.comp f) a = push g (push f a) := by
  let b := push (g.comp f) a
  have hs : supp b ⊆ range (g.comp f) := supp_push_subset ..
  have hs' : supp (pull g b) ⊆ range f := by
    intro y hy
    obtain ⟨x,hx⟩ := hs (show g y ∈ supp b from supp_pull g b hy)
    exact ⟨x, hg.injective hx⟩
  have he : pull (g.comp f) b = a := pull_push (hg.comp hf) ha
  change b = _
  rw [← he, pull_comp, push_pull hf hs']
  exact (push_pull hg (hs.trans (range_comp_subset_range f g))).symm

/-- Base change in a Cartesian square. -/
theorem pull_push_baseChange [NormalSpace Y] {W : Type*} [TopologicalSpace W]
    {f' : C(W,Z)} (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (u : C(W,X)) (v : C(Z,Y))
    (hsq : v.comp f' = f.comp u) (hr : v ⁻¹' range f ⊆ range f')
    (ha : IsClosed (f '' supp a)) :
    pull v (push f a) = push f' (pull u a) := by
  have h : supp (pull v (push f a)) ⊆ range f' :=
    (supp_pull ..).trans ((preimage_mono (supp_push_subset ..)).trans hr)
  have k := push_pull hf' h
  rw [← pull_comp, hsq, pull_comp, pull_push hf ha] at k
  exact k.symm

end cochainComplex

end Yamabe.Cohomology.AlexanderSpanier

end

end

end OAI
