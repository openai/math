module

public import OAI.NumberTheory.Langlands.LieCompact
public import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Simple ideals in a compact Lie algebra
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set
open scoped RealInnerProductSpace

section
variable {L : Type} [LieRing L] [LieAlgebra ℝ L]

/-- Working mostly with the submodule of an ideal. -/
def Stable (U : Submodule ℝ L) : Prop :=
  ∀ (x : L) {y}, y ∈ U → ⁅x,y⁆ ∈ U

def Stable.ideal {U : Submodule ℝ L} (h : Stable U) : LieIdeal ℝ L :=
  ⟨U, fun {x} => h x⟩

lemma Stable.flip {U : Submodule ℝ L} (h : Stable U) {x} (hx : x ∈ U) (y) : ⁅x,y⁆ ∈ U := by
  rw [← lie_skew]
  exact U.neg_mem (h y hx)

lemma Stable.simple [LieAlgebra.IsSimple ℝ L] {U : Submodule ℝ L}
    (h : Stable U) : U = ⊥ ∨ U = ⊤ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top h.ideal with e|e
  · exact .inl (congrArg LieSubmodule.toSubmodule e)
  · exact .inr (congrArg LieSubmodule.toSubmodule e)

def Central (x : L) : Prop := ∀ y : L, ⁅x,y⁆ = 0

variable [LieAlgebra.IsSimple ℝ L]

lemma exists_bracket (L : Type) [LieRing L] [LieAlgebra ℝ L] [LieAlgebra.IsSimple ℝ L] :
    ∃ x y : L, ⁅x,y⁆ ≠ 0 := by
  by_contra! h
  exact LieAlgebra.IsSimple.non_abelian ℝ ⟨h⟩

lemma brackets_span (U : Submodule ℝ L) (h : ∀ x y : L, ⁅x,y⁆ ∈ U) (z : L) : z ∈ U := by
  rcases Stable.simple (U:=U) (fun x _ _ => h ..) with rfl|rfl
  · obtain ⟨x,y,n⟩ := exists_bracket L
    exact (n (h x y)).elim
  · trivial
end

variable {G A B : Type} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [Group B] [TopologicalSpace B]

variable (A G) in
/-- Inclusion of an ideal (usually a simple one). -/
structure Petal where
  up : LieAlg A →ₗ⁅ℝ⁆ LieAlg G
  inj : Function.Injective up
  stable : Stable (LinearMap.range up.toLinearMap)

variable [IsCompactLie G]

lemma Central.zero [LieAlgebra.IsSimple ℝ (LieAlg G)] {x : LieAlg G}
    (h : Central x) : x = 0 := by
  suffices ⟪x,x⟫ = 0 from inner_self_eq_zero.mp this
  refine brackets_span (LinearMap.ker (innerₗ (LieAlg G) x)) (fun y z => ?_) x
  change ⟪x,⁅y,z⁆⟫ = 0
  rw [← LieAlg.inner_lie,h,inner_zero_left]

variable {U : Submodule ℝ (LieAlg G)}

lemma Stable.orth (h : Stable U) : Stable (Uᗮ) := by
  intro x y hy z hz
  rw [← LieAlg.inner_lie]
  exact hy _ (h.flip hz x)

lemma Stable.commute (h : Stable U) {x y} (hx : x ∈ U) (hy : y ∈ Uᗮ) : ⁅x,y⁆ = 0 :=
  inner_self_eq_zero.mp (h.orth x hy _ (h.flip hx y))

lemma Stable.proj_left (h : Stable U) (x y) :
    U.starProjection ⁅x,y⁆ = ⁅U.starProjection x,y⁆ := by
  have h0 := (U.starProjection_apply_eq_zero_iff).mpr
    (h.orth.flip (Submodule.sub_starProjection_mem_orthogonal x) y)
  rw [sub_lie,map_sub,Submodule.starProjection_eq_self_iff.mpr
    (h.flip (x:=U.starProjection x) (U.orthogonalProjectionOnto x).property y),sub_eq_zero] at h0
  exact h0

lemma Stable.lie_left (h : Stable U) {x} (hx : x ∈ U) (y) :
    ⁅x,y⁆ = ⁅x,U.starProjection y⁆ :=
  sub_eq_zero.mp ((lie_sub ..).symm.trans (h.commute hx (Submodule.sub_starProjection_mem_orthogonal y)))

namespace Petal
variable (p : Petal G A)

abbrev bed := LinearMap.range p.up.toLinearMap

omit [IsCompactLie G] in
lemma mem (x) : p.up x ∈ p.bed := ⟨x,rfl⟩

private theorem projection : ∃ d : LieAlg G →ₗ⁅ℝ⁆ LieAlg A,
    ∀ x, p.up (d x) = p.bed.starProjection x := by
  let e : LieAlg A ≃ₗ[ℝ] p.bed := LinearEquiv.ofInjective _ p.inj
  let d := e.symm.toLinearMap.comp p.bed.orthogonalProjectionOnto.toLinearMap
  have eq x : p.up (d x) = p.bed.starProjection x :=
    congrArg Subtype.val (e.apply_symm_apply (p.bed.orthogonalProjectionOnto x))
  refine ⟨⟨d,fun {x y} => p.inj ?_⟩,eq⟩
  change p.up (d ⁅x,y⁆) = p.up ⁅d x,d y⁆
  rw [eq,p.stable.proj_left,← eq,p.up.map_lie,eq y]
  exact p.stable.lie_left (p.mem _) y

@[no_expose] def down := p.projection.choose

lemma up_down (x) : p.up (p.down x) = p.bed.starProjection x :=
  p.projection.choose_spec x

@[simp] lemma down_up (x) : p.down (p.up x) = x :=
  p.inj ((p.up_down _).trans (Submodule.starProjection_eq_self_iff.mpr (p.mem x)))

lemma down_zero {x} : p.down x = 0 ↔ x ∈ p.bedᗮ := by
  rw [← p.inj.eq_iff,p.up_down,map_zero,p.bed.starProjection_apply_eq_zero_iff]

lemma commute (x) {y} (hy : p.down y = 0) : ⁅p.up x,y⁆ = 0 :=
  p.stable.commute (p.mem _) (p.down_zero.mp hy)

lemma lie_up (x y) : ⁅y,p.up x⁆ = p.up ⁅p.down y,x⁆ := by
  rw [p.up.map_lie, p.up_down, ← lie_skew, p.stable.lie_left (p.mem x), lie_skew]

variable [IsCompactLie A] [LieAlgebra.IsSimple ℝ (LieAlg A)]

lemma down_central {x : LieAlg G} (h : Central x) : p.down x = 0 :=
  Central.zero (fun y => p.inj ((p.lie_up y x).symm.trans ((h _).trans (map_zero _).symm)))

lemma down_natural [IsCompactLie B] (q : Petal B A) (f : LieAlg G →ₗ⁅ℝ⁆ LieAlg B)
    (h : ∀ x, f (p.up x) = q.up x) (x : LieAlg G) :
    p.down x = q.down (f x) := by
  refine sub_eq_zero.mp (Central.zero (fun y => ?_))
  rw [sub_lie,sub_eq_zero]
  apply q.inj
  rw [← q.lie_up, ← h, ← p.lie_up, f.map_lie, h]

lemma either {U} (h : Stable U) : p.bed ≤ U ∨ ∀ x ∈ U, p.down x = 0 := by
  have hs : Stable (U.comap p.up.toLinearMap) := by
    intro x y hy
    change p.up _ ∈ U
    rw [p.up.map_lie]
    exact h _ hy
  rcases hs.simple with n | n
  · right
    intro x hx
    apply Central.zero
    intro y
    have : ⁅p.down x,y⁆ ∈ U.comap p.up.toLinearMap := by
      change p.up _ ∈ U
      rw [← p.lie_up]
      exact h.flip hx _
    rwa [n] at this
  · left
    rintro _ ⟨x,rfl⟩
    have : x ∈ U.comap p.up.toLinearMap := by rw [n]; trivial
    exact this

lemma separate [IsCompactLie B] [LieAlgebra.IsSimple ℝ (LieAlg B)]
    (q : Petal G B) (n : p.bed ≠ q.bed) (x) : p.down (q.up x) = 0 := by
  rcases p.either q.stable with h|h
  · rcases q.either p.stable with k|k
    · exact (n (le_antisymm h k)).elim
    apply p.down_zero.mpr
    intro y hy
    rw [real_inner_comm]
    exact q.down_zero.mp (k y hy) _ (q.mem x)
  · exact h _ (q.mem x)

end Petal

/-- Minimal noncentral ideal. -/
structure Bud (U : Submodule ℝ (LieAlg G)) : Prop where
  stable : Stable U
  minimal : ∀ W, Stable W → W < U → W = ⊥
  vibrates : ¬ ∀ x ∈ U, Central x

lemma Bud.simple {L : Type} [LieRing L] [LieAlgebra ℝ L] (h : Bud U)
    (f : L →ₗ⁅ℝ⁆ LieAlg G) (inj : Function.Injective f) (ran : range f = U) :
    LieAlgebra.IsSimple ℝ L := by
  have mem x : f x ∈ U := ran.subset (mem_range_self x)
  have lower x : U.starProjection x ∈ range f := ran.symm.subset
    (show U.starProjection x ∈ U from (U.orthogonalProjectionOnto x).property)
  constructor
  · intro I
    let W := I.toSubmodule.map f.toLinearMap
    have le : W ≤ U := by rintro _ ⟨x,_,rfl⟩; exact mem x
    rcases le.eq_or_lt with eq|lt
    · right
      refine top_unique fun x _ => ?_
      obtain ⟨y,hy,e⟩ := eq.ge (mem x)
      exact (inj e) ▸ hy
    left
    have hw : Stable W := by
      rintro x _ ⟨y,hy,rfl⟩
      change ⁅x,f y⁆ ∈ W
      obtain ⟨a,ha⟩ := lower x
      rw [← lie_skew, h.stable.lie_left (mem y), ← ha,lie_skew, ← f.map_lie]
      exact ⟨_,I.lie_mem hy,rfl⟩
    refine bot_unique fun x hx => ?_
    have e : f x ∈ W := ⟨x,hx,rfl⟩
    rw [h.minimal W hw lt] at e
    exact inj (show f x = f 0 by rw [map_zero]; exact e)
  · rintro ⟨ab⟩
    apply h.vibrates
    intro x hx y
    obtain ⟨z,rfl⟩ := ran.symm.subset hx
    obtain ⟨a,ha⟩ := lower y
    rw [h.stable.lie_left hx, ← ha,← f.map_lie, ab, map_zero]

lemma Bud.simple_ideal (h : Bud U) : LieAlgebra.IsSimple ℝ h.stable.ideal :=
  h.simple { toLinearMap := U.subtype, map_lie' := rfl } Subtype.val_injective
    (by ext; exact ⟨by rintro ⟨x,rfl⟩; exact x.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩)

lemma bud_cover (N : Submodule ℝ (LieAlg G)) (z)
    (hc : ∀ x, Central x → ⟪x,z⟫ = 0)
    (h : ∀ U, Bud U → U ≤ N ∨ z ∈ Uᗮ) : z ∈ N := by
  suffices ∀ U, Stable U → ∀ y ∈ U, z-y ∈ Uᗮ → y ∈ N from
    this ⊤ (fun _ _ _ => trivial) z trivial (by rw [sub_self]; exact Submodule.zero_mem _)
  intro U
  induction U using WellFoundedLT.induction with
  | ind U ih =>
    intro s y hy zy
    by_cases m : ∀ W, Stable W → W < U → W = ⊥
    · by_cases n : U ≤ N
      · exact n hy
      have e : ⟪y,z⟫ = 0 := by
        by_cases c : ∀ x ∈ U, Central x
        · exact hc _ (c y hy)
        exact ((h U ⟨s,m,c⟩).resolve_left n) y hy
      have a := zy y hy
      rw [inner_sub_right,e,zero_sub,neg_eq_zero,inner_self_eq_zero] at a
      exact a ▸ N.zero_mem
    push Not at m
    obtain ⟨W,t,l,n⟩ := m
    let V := U ⊓ Wᗮ
    have st : Stable V := fun x _ p => ⟨s x p.1,t.orth x p.2⟩
    have lt : V < U := by
      refine lt_of_le_not_ge inf_le_left fun k => n (bot_unique fun x hx => ?_)
      exact inner_self_eq_zero.mp ((k (l.le hx)).2 x hx)
    let w := W.starProjection y
    have hw : w ∈ W := (W.orthogonalProjectionOnto y).property
    have v : y-w ∈ V := ⟨U.sub_mem hy (l.le hw),
      Submodule.sub_starProjection_mem_orthogonal _⟩
    rw [← sub_add_cancel y w]
    refine N.add_mem (ih V lt st _ v ?_) (ih W l t _ hw ?_)
    · intro x hx
      rw [sub_sub_eq_add_sub,add_sub_right_comm,inner_add_right,zy _ hx.1,zero_add,
        real_inner_comm]
      exact hx.2 w hw
    · intro x hx
      rw [← sub_add_sub_cancel z y w,inner_add_right,zy _ (l.le hx),zero_add]
      exact v.2 x hx

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
