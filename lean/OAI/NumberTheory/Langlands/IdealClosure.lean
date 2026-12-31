module

public import OAI.GroupTheory.Langlands.IdealLift.IdealAPI
import OAI.LieTheory.Langlands.SubTor.CenterBound
import OAI.LieTheory.Langlands.GeometryClosure
import OAI.NumberTheory.Langlands.LieUnits
import OAI.NumberTheory.Langlands.PeterWeylDual

/-!
# Proof of ideal lifting

For each intermediate Lie quotient `K` of the map `G → H`, lift the ideal
to `K` by orthogonal complement. This integrates to a closed connected
subgroup, compatibly over all the quotients. Its kernel over `H` is
central, hence uniformly bounded in size. It follows that the projective
system of these subgroups stabilizes, giving the desired Lie subgroup of `G`.
-/

noncomputable section

open OAI.NumberTheory.Langlands

open Function

universe u v

namespace OAI.NumberTheory.Langlands.LieAlg

/-! ### Algebra -/

private lemma spansLie_of_simple {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (h : LieAlgebra.IsSimple ℝ L) : SpansLie L := by
  let J : LieIdeal ℝ L :=
    { Submodule.span ℝ (Set.range (fun p : L × L => ⁅p.1, p.2⁆)) with
      lie_mem := fun {x y} _ => Submodule.subset_span ⟨(x, y), rfl⟩ }
  rcases h.eq_bot_or_eq_top J with e|e
  · exfalso
    apply h.non_abelian
    constructor
    intro x y
    have : ⁅x, y⁆ ∈ J := Submodule.subset_span ⟨(x, y), rfl⟩
    rwa [e] at this
  exact congrArg LieSubmodule.toSubmodule e

open scoped RealInnerProductSpace

variable {H : Type v} [Group H] [TopologicalSpace H] [IsCompactLie H]

private lemma exists_sec {K : Type v} [Group K] [TopologicalSpace K] [IsCompactLie K]
    (p : K →ₜ* H) (hp : Surjective p) :
    ∃ s : LieAlg H →ₗ[ℝ] LieAlg K, (∀ y, map p (s y) = y) ∧
      ∀ x y, s ⁅map p x, y⁆ = ⁅x, s y⁆ := by
  let J := LinearMap.ker (map p).toLinearMap
  have hJ : ∀ x : LieAlg K, ∀ y ∈ J, ⁅x, y⁆ ∈ J := by
    intro x y hy
    change map p y = 0 at hy
    change map p _ = 0
    rw [LieHom.map_lie, hy, lie_zero]

  let g := (map p).toLinearMap.domRestrict Jᗮ
  have hg : Bijective g := by
    constructor
    · refine (injective_iff_map_eq_zero g).mpr fun x hx => Subtype.ext ?_
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp (x.property _ hx)
    · intro y
      obtain ⟨x, rfl⟩ := map_surjective p hp y
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := J) x
      exact ⟨⟨b, hb⟩, by rw [map_add, show map p a = 0 from ha, zero_add]; rfl⟩
  let s := (LinearEquiv.ofBijective g hg).symm
  have hs (y) : map p (s y) = y := (s.symm_apply_apply y)
  refine ⟨Jᗮ.subtype.comp s.toLinearMap, hs, fun x y => ?_⟩
  let z : Jᗮ := ⟨_, orthogonal_isIdeal J hJ x _ (s y).property⟩
  suffices s ⁅map p x, y⁆ = z by exact congrArg Subtype.val this
  apply hg.1
  change map p (s _) = map p ⁅x, (s y).val⁆
  rw [hs, LieHom.map_lie, hs]

/-! ### Quotients -/

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

structure Factor (f : G →ₜ* H) where
  K : Type v
  [group : Group K]
  [top : TopologicalSpace K]
  [lie : IsCompactLie K]
  q : G →ₜ* K
  p : K →ₜ* H
  surj : Surjective q
  psurj : Surjective p
  eqn (g : G) : p (q g) = f g

attribute [local instance] Factor.group Factor.top Factor.lie

variable {f : G →ₜ* H}

omit [IsTopologicalGroup G] [T2Space G] in
private lemma factor_through {K : Type v} [Group K] [TopologicalSpace K] [IsMatrixLie K]
    (hf : Surjective f) (q : G →ₜ* K) :
    ∃ F : Factor f, ∃ r : F.K →ₜ* K, ∀ x, r (F.q x) = q x := by
  let φ := f.prod q
  let D := φ.toMonoidHom.range
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_range φ.continuous)
  have : IsCompactLie D := IsLie.isCompactLie D
  let F : Factor f := {
    K := D
    q := φ.codRestrict D (fun x => ⟨x, rfl⟩)
    p := (ContinuousMonoidHom.fst H K).comp D.subtypeₜ
    surj := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
    psurj := fun y => by
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨⟨_, x, rfl⟩, rfl⟩
    eqn := fun _ => rfl
  }
  exact ⟨F, (ContinuousMonoidHom.snd H K).comp D.subtypeₜ, fun _ => rfl⟩

private def Finer (F Q : Factor f) : Prop :=
  ∃ r : F.K →ₜ* Q.K, ∀ x, r (F.q x) = Q.q x

omit [IsTopologicalGroup G] [T2Space G] in
private lemma finer_pair (hf : Surjective f) (F Q : Factor f) :
    ∃ R, Finer R F ∧ Finer R Q := by
  obtain ⟨R, r, h⟩ := factor_through hf (F.q.prod Q.q)
  exact ⟨R,
    ⟨(ContinuousMonoidHom.fst ..).comp r, fun x => congrArg Prod.fst (h x)⟩,
    ⟨(ContinuousMonoidHom.snd ..).comp r, fun x => congrArg Prod.snd (h x)⟩⟩

open scoped Matrix.Norms.Operator in
private lemma separate (hf : Surjective f) {x y : G}
    (h : ∀ F : Factor f, F.q x = F.q y) : x = y := by
  by_contra ne
  obtain ⟨X, hX⟩ := urep_separate (isClosed_singleton (x := y)) ne
  let φ : G →ₜ* (Matrix (Fin X.dim) (Fin X.dim) ℂ)ˣ :=
    ⟨X.ρ.toHomUnits, Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr X.continuous_ρ⟩
  obtain ⟨F, r, hr⟩ := factor_through hf (f.prod φ)
  have : (f.prod φ) x = (f.prod φ) y := by rw [← hr, ← hr, h]
  exact hX y rfl (congrArg Units.val (congrArg Prod.snd this))

namespace Factor

open LieTheory.Langlands

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

variable (I : LieIdeal ℝ (LieAlg H)) (F : Factor f)

def lift : LieAlg H →ₗ[ℝ] LieAlg F.K := (exists_sec F.p F.psurj).choose

lemma right (x) : map F.p (F.lift x) = x := (exists_sec F.p F.psurj).choose_spec.1 x

lemma bracket (x y) : F.lift ⁅map F.p x, y⁆ = ⁅x, F.lift y⁆ :=
  (exists_sec F.p F.psurj).choose_spec.2 x y

def inj : I →ₗ⁅ℝ⁆ LieAlg F.K where
  toLinearMap := F.lift.domRestrict I.toSubmodule
  map_lie' := by
    intro x y
    change F.lift ⁅x.val, y.val⁆ = ⁅F.lift x, F.lift y⁆
    rw [← F.bracket, F.right]

lemma inj_ideal (x : LieAlg F.K) :
    ∀ y ∈ LinearMap.range (F.inj I).toLinearMap,
      ⁅x, y⁆ ∈ LinearMap.range (F.inj I).toLinearMap := by
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨⁅map F.p x, y.val⁆, I.lie_mem y.property⟩, F.bracket ..⟩

abbrev B := expSubgroup (F.inj I)

def pre := (F.B I).comap F.q.toMonoidHom

abbrev down : F.B I →ₜ* H := F.p.comp (F.B I).subtypeₜ

abbrev ker := (F.down I).toMonoidHom.ker

lemma down_lift (x : I) : map (F.down I) (expLift (F.inj I) x) = x := by
  rw [down, map_comp, LieHom.comp_apply, map_expLift]
  exact F.right x

variable {I} (h : SpansLie I)
include h

lemma onto : Surjective (expLift (F.inj I)) :=
  surjective_expLift _ (F.inj_ideal I) h

lemma down_inj : Injective (map (F.down I)) := by
  intro x y
  obtain ⟨x, rfl⟩ := F.onto h x
  obtain ⟨y, rfl⟩ := F.onto h y
  rw [down_lift, down_lift]
  exact fun e => congrArg _ (Subtype.ext e)

lemma down_range : Set.range (map (F.down I)) = I := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := F.onto h x
    rw [F.down_lift]
    exact x.property
  · intro x hx
    exact ⟨_, F.down_lift I ⟨x, hx⟩⟩

lemma bound : Finite (F.ker I) ∧ Nat.card (F.ker I) ≤ 3 ^ Module.finrank ℝ I := by
  obtain ⟨cf, b⟩ := SubTor.center_bound (noCentralLie_expSubgroup (F.inj I) h)
  have le : F.ker I ≤ Subgroup.center (F.B I) := by
    intro g hg
    apply (Ad_eq_id_iff g).mp
    intro x
    apply F.down_inj h
    rw [map_Ad, show F.down I g = 1 from hg, Ad_one]
  refine ⟨Finite.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le),
    (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective le)).trans
      (b.trans (Nat.pow_le_pow_right (by decide) ?_))⟩
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (expLift (F.inj I)).toLinearMap) (F.onto h)

variable {F Q : Factor f} {r : F.K →ₜ* Q.K}
  (hr : ∀ x, r (F.q x) = Q.q x)

include hr
omit h [IsCompactLie H] in
lemma p_map (z) : Q.p (r z) = F.p z := by
  obtain ⟨x, rfl⟩ := F.surj z
  rw [hr, F.eqn, Q.eqn]

lemma image : r '' F.B I = (Q.B I : Set Q.K) := by
  apply image_expSubgroup
  apply h.ext (f := ((map r).comp (F.inj I)).toLinearMap) (g := (Q.inj I).toLinearMap)
  have eq (z) : map Q.p (map r z) = map F.p z := by
    change ((map Q.p).comp (map r)) z = _
    rw [← map_comp, show Q.p.comp r = F.p from ContinuousMonoidHom.ext (p_map hr)]
  intro x y
  change map r (F.lift ⁅x.val, y.val⁆) = Q.lift ⁅x.val, y.val⁆

  have sur : Surjective r := fun y => by
    obtain ⟨g, rfl⟩ := Q.surj y; exact ⟨_, hr g⟩
  obtain ⟨z, hz⟩ := map_surjective r sur (Q.lift x)
  have zx : map F.p z = x := by rw [← eq, hz, Q.right]
  calc
    _ = ⁅map r z, map r (F.lift y)⁆ := by rw [← LieHom.map_lie, ← F.bracket, zx]
    _ = _ := by
      rw [hz, ← lie_skew, ← Q.bracket, eq, F.right, ← map_neg, lie_skew]

omit hr in
lemma pre_le (hq : Finer F Q) : F.pre I ≤ Q.pre I := by
  obtain ⟨r, hr⟩ := hq
  intro x hx
  exact (image h hr).subset ⟨_, hx, hr x⟩

omit hr in
lemma q_image (hq : Finer F Q) : Q.q '' (F.pre I) = (Q.B I : Set Q.K) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.image_subset_iff.mpr (pre_le h hq)
  obtain ⟨r, hr⟩ := hq
  rw [← image h hr]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨x, rfl⟩ := F.surj x
  exact ⟨x, hx, (hr x).symm⟩
lemma stable (max : Nat.card (F.ker I) ≤ Nat.card (Q.ker I))
    (x : F.K) (hx : x ∈ F.B I) (he : r x = 1) : x = 1 := by
  have := (F.bound h).1
  have := (Q.bound h).1
  let g : F.ker I → Q.ker I := fun z =>
    ⟨⟨_, (image h hr).subset ⟨_, z.val.property, rfl⟩⟩,
      (p_map hr _).trans z.property⟩
  have sur : Surjective g := by
    rintro ⟨⟨y, hy⟩, yk⟩
    obtain ⟨z, hz, rfl⟩ := (image h hr).symm.subset hy
    exact ⟨⟨⟨z, hz⟩, (p_map hr _).symm.trans yk⟩, rfl⟩
  obtain ⟨e⟩ := Finite.card_eq.mp (max.antisymm (Nat.card_le_card_of_surjective g sur))
  have inj := (Finite.injective_iff_surjective_of_equiv e).mpr sur
  have xk : F.p x = 1 := by rw [← p_map hr, he, map_one]
  have : (⟨⟨x, hx⟩, xk⟩ : F.ker I) = 1 :=
    inj (Subtype.ext (Subtype.ext (he.trans (map_one r).symm)))
  exact congrArg (fun z : F.ker I => z.val.val) this

end Factor

/-! ### Intersection -/

variable (f) (I : LieIdeal ℝ (LieAlg H))

def joint : Subgroup G := ⨅ F : Factor f, F.pre I

variable {f}

def proj (F : Factor f) : joint f I →ₜ* F.B I :=
  (F.q.comp (joint f I).subtypeₜ).codRestrict _
    (fun x => Subgroup.mem_iInf.mp x.property F)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
lemma closed_pre (F : Factor f) : IsClosed (F.pre I : Set G) :=
  (inferInstance : IsClosed (F.B I : Set F.K)).preimage F.q.continuous

omit [CompactSpace G] [T2Space G] in
lemma normalizes :
    Subgroup.connectedComponentOfOne G ≤ Subgroup.normalizer (joint f I : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [joint, Subgroup.mem_iInf, Subgroup.mem_iInf]
  apply forall_congr'
  intro F
  change F.q g ∈ F.B I ↔ F.q _ ∈ F.B I
  rw [map_mul, map_mul, map_inv]
  have xc := (show Continuous F.q from F.q.continuous).mapsTo_connectedComponent 1 hx
  rw [map_one] at xc
  exact Subgroup.mem_normalizer_iff.mp
    (normalizes_expSubgroup _ (F.inj_ideal I) xc) _

variable {I} (hf : Surjective f) (h : SpansLie I)
include hf h

omit [IsTopologicalGroup G] [T2Space G] in
lemma onto_proj (Q : Factor f) : Surjective (proj I Q) := by
  rintro ⟨y, hy⟩
  let S (F : Factor f) : Set G := (F.pre I : Set G) ∩ Q.q ⁻¹' {y}
  have cl (F) : IsClosed (S F) :=
    (closed_pre I F).inter (isClosed_singleton.preimage Q.q.continuous)
  have ne (F) : (S F).Nonempty := by
    obtain ⟨R, hr, hq⟩ := finer_pair hf F Q
    obtain ⟨x, hx, e⟩ := (Factor.q_image h hq).symm.subset hy

    exact ⟨x, Factor.pre_le h hr hx, e⟩
  have dir : Directed (· ⊇ ·) S := by
    intro F Q'
    obtain ⟨R, h₁, h₂⟩ := finer_pair hf F Q'
    exact ⟨R, fun _ hx => ⟨Factor.pre_le h h₁ hx.1, hx.2⟩,
      fun _ hx => ⟨Factor.pre_le h h₂ hx.1, hx.2⟩⟩
  have : Nonempty (Factor f) := ⟨Q⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S dir ne
    (fun F => (cl F).isCompact) cl
  rw [Set.mem_iInter] at hx
  exact ⟨⟨x, Subgroup.mem_iInf.mpr (fun F => (hx F).1)⟩, Subtype.ext (hx Q).2⟩

lemma exists_injective_proj : ∃ Q : Factor f, Injective (proj I Q) := by
  obtain ⟨F, -⟩ := factor_through hf f
  let D := Set.range fun F : Factor f => Nat.card (F.ker I)
  have bd : BddAbove D :=
    ⟨_, Set.forall_mem_range.mpr (fun F => (F.bound h).2)⟩
  obtain ⟨Q, hQ⟩ := Nat.sSup_mem (s := D) ⟨_, F, rfl⟩ bd
  refine ⟨Q, (injective_iff_map_eq_one _).mpr ?_⟩
  rintro ⟨x, hx⟩ he
  have e : Q.q x = 1 := congrArg Subtype.val he
  refine Subtype.ext (separate hf (x := x) (y := 1) (fun F => ?_))
  obtain ⟨R, ⟨r, hr⟩, s, hs⟩ := finer_pair hf Q F

  have le : Nat.card (R.ker I) ≤ Nat.card (Q.ker I) :=
    (le_csSup bd ⟨R, rfl⟩).trans hQ.ge
  have eq : R.q x = 1 :=
    Factor.stable h hr le _ (Subgroup.mem_iInf.mp hx R) ((hr _).trans e)
  rw [← hs, eq, map_one, map_one]

end OAI.NumberTheory.Langlands.LieAlg

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands
open Langlands.LieAlg
attribute [local instance] Factor.group Factor.top Factor.lie

public instance : IdealLift.{u, v} where
  exists_simple_lift {G H} _ _ _ _ _ _ _ _ f hf I hI := by
    have h := spansLie_of_simple hI
    obtain ⟨Q, hi⟩ := exists_injective_proj hf h
    let A := joint f I
    have : CompactSpace A := by
      apply isCompact_iff_compactSpace.mp
      apply IsClosed.isCompact
      rw [show A = joint f I from rfl, joint, Subgroup.coe_iInf]
      exact isClosed_iInter (closed_pre I)
    have : IsLie A := IsLie.of_injective _ (proj I Q).continuous hi
    have : IsCompactLie A := IsLie.isCompactLie _
    refine ⟨A, this, ?_, normalizes I, ?_⟩
    · have cont : Continuous (proj I Q) := (proj I Q).continuous
      rw [connectedSpace_iff_univ]
      refine ⟨Set.univ_nonempty, ?_⟩
      rw [← (cont.isClosedEmbedding hi).isInducing.isPreconnected_image,
        Set.image_univ, (onto_proj hf h Q).range_eq]
      exact isPreconnected_univ
    rw [show f.comp A.subtypeₜ = (Q.down I).comp (proj I Q)
      from ContinuousMonoidHom.ext (fun x => (Q.eqn x).symm), map_comp]
    exact ⟨(Q.down_inj h).comp (map_injective _ hi),
      ((map_surjective _ (onto_proj hf h Q)).range_comp (map (Q.down I))).trans
        (Q.down_range h)⟩

end OAI.NumberTheory.Langlands
