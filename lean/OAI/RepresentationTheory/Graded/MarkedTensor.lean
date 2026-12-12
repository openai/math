import OAI.Geometry.ExoticSphere.Disk.EquivariantAssembly
import OAI.RepresentationTheory.Graded.MarkedClasses

/-!
Tensor decompositions identify the marked and unmarked parts of a charged system.
-/

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open Category MonoidalCategory

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {x y z a b : J} {L : SlotSystem J}
  {G : Type} [Group G] {S : DilationGroup G} {X : ChargedSystem.Doubled L S.O}

open OnCohomology
variable {p : x ⟶ a} {q : x ⟶ b}

section

variable {U V W Y : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup Y] [Module ℂ U] [Module ℂ V] [Module ℂ W] [Module ℂ Y]

private theorem id_inj : Function.Injective (LinearMap.id : U →ₗ[ℂ] U) :=
  Function.injective_id

private theorem prod_zero {f : V →ₗ[ℂ] W} {g : V →ₗ[ℂ] Y}
    (h : Function.Injective (f.prod g)) {t : U ⊗[ℂ] V}
    (l : TensorProduct.map LinearMap.id f t = 0)
    (r : TensorProduct.map LinearMap.id g t = 0) :
    t = 0 := by
  apply tensor_inj id_inj h
  rw [map_zero]
  have e (s : U ⊗[ℂ] V) :
      TensorProduct.map LinearMap.id (f.prod g) s =
        TensorProduct.map LinearMap.id (LinearMap.inl ℂ W Y)
          (TensorProduct.map LinearMap.id f s) +
        TensorProduct.map LinearMap.id (LinearMap.inr ℂ W Y)
          (TensorProduct.map LinearMap.id g s) := by
    induction s with
    | add _ _ h k => simp only [map_add,h,k]; abel
    | tmul => simp [← TensorProduct.tmul_add]
  rw [e, l, r, map_zero, map_zero, add_zero]

end

namespace OnCohomology

variable {W : ChargedSystem J}

theorem blank_fork (h : W.Segal) (c : Cuts p q) :
    Function.Bijective (splitMap W c .unmarked) := by
  have t : Function.Bijective (inducedMap (W.split c .unmarked)) :=
    (quasi_iff_total (W.split c .unmarked)).mp (h.unmarked_quasiIso c)
  exact (OnCohomology.kunneth (W.obj a false) (W.obj b false)).symm.bijective.comp t

def markedKunneth (h : W.Segal) (c : Cuts p q) :
    cohomology (W.obj x true) ≃ₗ[ℂ]
      (cohomology (W.obj a true) ⊗[ℂ] cohomology (W.obj b false)) ×
      (cohomology (W.obj a false) ⊗[ℂ] cohomology (W.obj b true)) :=
  LinearEquiv.ofBijective ((splitMap W c .left).prod (splitMap W c .right))
    (((OnCohomology.kunneth _ _).symm.prodCongr (OnCohomology.kunneth _ _).symm).bijective.comp
        (h.marked c))

theorem detect (h : W.Segal) (c : Cuts p q)
    {t u : cohomology (W.obj x true)}
    (l : splitMap W c .left t = splitMap W c .left u)
    (r : splitMap W c .right t = splitMap W c .right u) :
    t = u :=
  (markedKunneth h c).injective (Prod.ext l r)

private theorem detect_zero {U : Type} [AddCommGroup U] [Module ℂ U]
    (h : W.Segal) (c : Cuts p q)
    {t : U ⊗[ℂ] cohomology (W.obj x true)}
    (l : TensorProduct.map LinearMap.id (splitMap W c .left) t = 0)
    (r : TensorProduct.map LinearMap.id (splitMap W c .right) t = 0) :
    t = 0 :=
  prod_zero (markedKunneth h c).injective l r

theorem marked_empty_subsingleton (W : ChargedSystem J) (hx : IsEmpty (Slot x)) :
    Subsingleton (cohomology (W.obj x true)) := by
  constructor
  intro t u
  obtain ⟨_, _, rfl⟩ := rep t
  obtain ⟨_, _, rfl⟩ := rep u
  exact classOf_congr ((W.split_empty hx).allEq _ _)

abbrev dil (W : ChargedSystem J) (z : GradingTorus) (x : J) (i : Bool) :=
  scale (cohomologyGrading (W.obj x i).cx) z

end OnCohomology

namespace MarkedTensor

variable (s : UnmarkedCoordinates S X) (h : X.Segal)

local notation:max "K" x:arg => cohomology (X.obj x true)
local notation:max "Q" x:arg => DilationGroup.O (L.dilationGroup S x)

private def identifyUnmarked (_c : Cuts p q) :
    ((K a ⊗[ℂ] Q b) × (K b ⊗[ℂ] Q a)) ≃ₗ[ℂ]
      (K a ⊗[ℂ] cohomology (X.obj b false)) × (cohomology (X.obj a false) ⊗[ℂ] K b) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ (K a)) (s.coordinateEquiv b)).prodCongr
    ((TensorProduct.comm ℂ _ _) ≪≫ₗ
      TensorProduct.congr (s.coordinateEquiv a) (LinearEquiv.refl ℂ (K b)))

private def tensorDecomposition (c : Cuts p q) :
    ((K a ⊗[ℂ] Q b) × (K b ⊗[ℂ] Q a)) ≃ₗ[ℂ] K x :=
  identifyUnmarked s c ≪≫ₗ (markedKunneth h c).symm

private theorem markedKunneth_tensorDecomposition (c : Cuts p q) (r) :
    markedKunneth h c (tensorDecomposition s h c r) = identifyUnmarked s c r :=
  (markedKunneth h c).apply_symm_apply (identifyUnmarked s c r)

def join (c : Cuts p q) :
    K a →ₗ[ℂ] Q b →ₗ[ℂ] K x :=
  TensorProduct.curry ((tensorDecomposition s h c).toLinearMap ∘ₗ LinearMap.inl ℂ _ _)

private theorem forward (c : Cuts p q) (t φ) :
    markedKunneth h c (join s h c t φ) = (t ⊗ₜ[ℂ] s.coordinateEquiv b φ, 0) := by
  change markedKunneth h c (tensorDecomposition s h c (t ⊗ₜ[ℂ] φ, 0)) = _
  rw [markedKunneth_tensorDecomposition]
  rw [identifyUnmarked, LinearEquiv.prodCongr_apply]
  dsimp only
  rw [map_zero]
  simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply]

theorem left (c : Cuts p q) (t φ) :
    splitMap X.toChargedSystem c .left (join s h c t φ) = t ⊗ₜ[ℂ] s.coordinateEquiv b φ :=
  congrArg Prod.fst (forward s h c t φ)

theorem right (c : Cuts p q) (t φ) :
    splitMap X.toChargedSystem c .right (join s h c t φ) = 0 :=
  congrArg Prod.snd (forward s h c t φ)

theorem left_rev (c : Cuts p q) (t φ) :
    splitMap X.toChargedSystem c .left (join s h c.flip t φ) = 0 :=
  (OnCohomology.flip X.toChargedSystem s.evenCohomology c.flip .right (join s h c.flip t φ)).trans
    (by rw [right, map_zero])

theorem right_rev (c : Cuts p q) (t φ) :
    splitMap X.toChargedSystem c .right (join s h c.flip t φ) = s.coordinateEquiv a φ ⊗ₜ[ℂ] t :=
  (OnCohomology.flip X.toChargedSystem s.evenCohomology c.flip .left (join s h c.flip t φ)).trans
    (by rw [left, TensorProduct.comm_tmul])

private theorem rev (c : Cuts p q) (t φ) :
    join s h c.flip t φ = tensorDecomposition s h c (0, t ⊗ₜ[ℂ] φ) := by
  apply (markedKunneth h c).injective
  rw [markedKunneth_tensorDecomposition]
  change (splitMap X.toChargedSystem c .left (join s h c.flip t φ),
      splitMap X.toChargedSystem c .right (join s h c.flip t φ)) = _
  rw [left_rev, right_rev]
  rw [identifyUnmarked, LinearEquiv.prodCongr_apply]
  dsimp only
  rw [map_zero]
  simp only [LinearEquiv.trans_apply, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]

def joins (c : Cuts p q) :
    ((K a ⊗[ℂ] Q b) × (K b ⊗[ℂ] Q a)) →ₗ[ℂ] K x :=
  (TensorProduct.lift (join s h c)).coprod (TensorProduct.lift (join s h c.flip))

private theorem joins_eq (c : Cuts p q) :
    joins s h c = (tensorDecomposition s h c).toLinearMap := by
  ext
  · simp [joins]; rfl
  · simp [joins]
    apply rev s h c

theorem bijective (c : Cuts p q) : Function.Bijective (joins s h c) := by
  rw [joins_eq]
  exact (tensorDecomposition s h c).bijective

theorem induction (c : Cuts p q)
    {P : K x → Prop}
    (_zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (inl : ∀ t φ, P (join s h c t φ))
    (inr : ∀ t φ, P (join s h c.flip t φ)) :
    ∀ t, P t := by
  intro t
  obtain ⟨⟨u, v⟩, rfl⟩ := (bijective s h c).2 t
  refine add (TensorProduct.lift (join s h c) u) (TensorProduct.lift (join s h c.flip) v) ?_ ?_
  · induction u with
    | add _ _ f g => rw [map_add]; exact add _ _ f g
    | tmul => rw [TensorProduct.lift.tmul]; apply inl
  · induction v with
    | add _ _ f g => rw [map_add]; exact add _ _ f g
    | tmul => rw [TensorProduct.lift.tmul]; apply inr

theorem act (c : Cuts p q) (g t φ) :
    cohomologyAction s.boundedSystem x true g (join s h c t φ) =
      join s h c
        (cohomologyAction s.boundedSystem a true (L.part2 c.fst g) t)
        ((L.dilationGroup S b).regular.twoSided (L.part2 c.snd g) φ) := by
  apply detect h c
  · rw [fork_action, left, left, s.coordinateEquiv_act, TensorProduct.map_tmul]
  · rw [fork_action, right, right, map_zero]

theorem scale_eq (c : Cuts p q) (z t φ) :
    dil X.toChargedSystem z x true (join s h c t φ) =
      join s h c
        (dil X.toChargedSystem z a true t)
        (scale (L.dilationGroup S b).levels z φ) := by
  unfold dil
  apply detect h c
  · rw [(fork_grade _ _ _).scale, left, left, scale_tmul]
    have e := (s.coordinateEquiv_grade b).scale z φ
    rw [LinearEquiv.coe_coe] at e
    rw [e]
  · rw [(fork_grade _ _ _).scale, right, right, map_zero]

theorem natural {a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
    {p' : y ⟶ a'} {q' : y ⟶ b'}
    (cx : Cuts p q) (cy : Cuts p' q')
    (hf : Active f) (hl : Active l) (hr : Active r)
    (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r)
    (t : K a) (φ : Q b) (ψ : Q b')
    (e : ∀ g, ev g ψ = ev (L.pull hr g) φ) :
    atMap X.toChargedSystem hf true (join s h cx t φ) =
      join s h cy (atMap X.toChargedSystem hl true t) ψ := by
  apply detect h cy
  · rw [OnCohomology.natural _ cx cy hf hl hr el er, left, left,
      TensorProduct.map_tmul, s.coordinateEquiv_map hr φ ψ e]
  · rw [OnCohomology.natural _ cx cy hf hl hr el er, right, right, map_zero]

theorem unit {e : J} {l : x ⟶ x} {r : x ⟶ e}
    (c : Cuts l r) (el : l = 𝟙 x) (he : IsEmpty (Slot e)) (t) :
    join s h c t 1 = t := by
  apply unitClass_cancel
  have eq := OnCohomology.cons X.toChargedSystem c.flip el he true (join s h c t 1)
  have w := right_rev s h c.flip t 1
  change splitMap X.toChargedSystem c.flip (.nil true) (join s h c t 1) = _ at w
  rw [← eq, w, TensorProduct.map_tmul, s.unit_one]
  rfl

theorem assoc {c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {v : bc ⟶ c}
    {l : x ⟶ a} {d : x ⟶ c}
    (A : Cuts p q) (B : Cuts r v)
    (F : Cuts i d) (H : Cuts l j)
    (e₁ : i ≫ p = l) (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ v = d)
    (t : K a) (φ : Q b) (ψ : Q c) (η : Q bc)
    (e : ∀ g, ev g η = ev (L.part B.fst g) φ * ev (L.part B.snd g) ψ) :
    join s h F (join s h A t φ) ψ = join s h H t η := by
  apply detect h H
  · apply tensor_inj id_inj (blank_fork h B).1
    rw [← OnCohomology.coassoc _ A B F H e₁ e₂ e₃ .left .unmarked .left .left,
      left, left, TensorProduct.map_tmul, TensorProduct.map_tmul, left,
      s.coordinateEquiv_fork B η φ ψ e, TensorProduct.assoc_tmul]
    rfl
  · rw [right]
    apply detect_zero h B
    · rw [← OnCohomology.coassoc _ A B F H e₁ e₂ e₃ .right .left .left .right,
        left, TensorProduct.map_tmul, right, TensorProduct.zero_tmul, map_zero]
    · rw [← OnCohomology.coassoc _ A B F H e₁ e₂ e₃ .unmarked .right .right .right,
        right, map_zero, map_zero]

end MarkedTensor

end

end OAI.RepresentationTheory.Graded.ChargeTruncation

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open OnCohomology OAI.Geometry.ExoticSphere.Disk.EquivariantModules
  OAI.CategoryTheory.GroupoidCoefficients

universe u v
variable {G : Type} [Group G] {S : DilationGroup G}
variable {J : Type u} [Category.{v} J] [HasProjections J]

theorem finite_slots (x : J) :
    Finite ((SlotSystem.slots J).slotsAt x) :=
  inferInstanceAs (Finite (Slot x))

attribute [local instance] finite_slots

namespace Indices

variable {X : ChargedSystem.Doubled (SlotSystem.slots J) S.O}
    (s : UnmarkedCoordinates S X) (h : X.Segal)

def markedSystem : EquivariantDiagram S.regular (fun x : J => cohomology (X.obj x true)) where
  act x := cohomologyAction s.boundedSystem x true
  map hf := atMap X.toChargedSystem hf true
  join c := MarkedTensor.join s h c
  map_id x k := by rw [atMap,X.map_id,run_id]
  map_comp hf hg k := by
    unfold atMap
    rw [X.map_comp hf hg, run_comp]
  map_act hf a b := atMap_action s.boundedSystem hf true (a, b)
  join_act c a b k φ := (MarkedTensor.act s h c (a, b) k φ).symm
  natural cx cy hf hl hm el em k φ :=
    MarkedTensor.natural s h cx cy hf hl hm el em k φ _ (ev_push hm φ)
  unit c hb := MarkedTensor.unit s h c rfl hb
  assoc d e f g e₁ e₂ e₃ k φ ψ :=
    MarkedTensor.assoc s h d e f g e₁ e₂ e₃ k φ ψ (fill S.O e.fst φ * fill S.O e.snd ψ)
      (fun _ => by rw [map_mul]; rfl)

theorem linear : (markedSystem s h).Linear where
  subsingleton_empty he := marked_empty_subsingleton _ he
  bijective c := MarkedTensor.bijective s h c

theorem compatible_dilations (z : GradingTorus) :
    (markedSystem s h).RespectsAutomorphism (S.ν_reg z)
      (fun x => dil X.toChargedSystem z x true) where
  act x g k t :=
    (coCompatibleAction (s.boundedSystem.compatibleAction x true)).compat z (g, k) t
  map hf t :=
    ((chainCompatible_map (X.map hf true)).graded_co.scale z t).symm
  join {x a b _ _} c t φ := by
    have e : (regular_comp (S.ν_reg z) b).pull φ =
        scale ((SlotSystem.slots J).dilationGroup S b).levels z φ :=
      ev_ext fun g => (((SlotSystem.slots J).dilationGroup S b).ev_scale z φ g).symm
    rw [e]
    exact MarkedTensor.scale_eq s h c z t φ

/-! ## Disk representation -/

abbrev invariantsSpace (o : J) :=
  rightInvariants (cohomologyAction s.boundedSystem o true)

theorem stable (o : J) :
    GradedSubspace (cohomologyGrading (X.obj o true).cx) (invariantsSpace s o) := by
  intro z t ht g
  have f := (coCompatibleAction (s.boundedSystem.compatibleAction o true)).compat z (1, g) t
  have e :
      (pairDilationGroup (SlotSystem.slots J) S o).ν z (1, g) =
        (1, ((SlotSystem.slots J).dilationGroup S o).ν z g) :=
    Prod.ext (map_one (((SlotSystem.slots J).dilationGroup S o).ν z)) rfl
  rw [e] at f
  exact f.symm.trans (congrArg (dil X.toChargedSystem z o true) (ht _))

private theorem compatible (o : J) :
    S.Compat (Indices.stable s o).sub (diagonalRep (markedSystem s h) o) := by
  intro z g t
  have e (u : invariantsSpace s o) :
      (scale (Indices.stable s o).sub z u).val =
        dil X.toChargedSystem z o true u.val :=
    (Indices.stable s o).into.scale z u
  apply Subtype.ext
  rw [e]
  change _ = cohomologyAction s.boundedSystem o true ((fun _ => g), 1)
    (scale (Indices.stable s o).sub z t).val
  rw [e]
  have f :=
    (coCompatibleAction (s.boundedSystem.compatibleAction o true)).compat z ((fun _ => g), 1) t.val
  have p :
      (pairDilationGroup (SlotSystem.slots J) S o).ν z ((fun _ => g), 1) =
        ((fun _ => S.ν z g), 1) :=
    Prod.ext rfl (map_one (((SlotSystem.slots J).dilationGroup S o).ν z))
  rw [p] at f
  exact f

private theorem high {A : Cochain} (d : Morita.VanishesBelow A 2) :
    SupportedIn (cohomologyGrading A.cx) (fun i => 2 ≤ totalDegree i) :=
  fun _ _ hx ne => le_of_not_gt fun low => ne (d low hx)

abbrev disk (o : J) (d : Morita.VanishesBelow (X.obj o true) 2) : CoefficientModule S where
  V := invariantsSpace s o
  L := (Indices.stable s o).sub
  ρ := diagonalRep (markedSystem s h) o
  compat := compatible s h o
  high := (high d).preimage (Indices.stable s o).into (invariantsSpace s o).subtype_injective

variable {s h}
    {p : ProjectedDiagram (markedSystem s h) (fun _ _ _ => false)}
    {o : J} (r : Evaluation p o)

private theorem grade (d : Morita.VanishesBelow (X.obj o true) 2) (x : J) :
    Graded.PreservesDegree (cohomologyGrading (X.obj x true).cx)
      ((disk s h o d).productModule ((SlotSystem.slots J).slotsAt x)).L (r.read x) := by
  refine graded_iff.mpr (fun z t => ?_)
  funext i
  rw [CoefficientModule.productModule_scale]
  apply Subtype.ext
  exact (r.twist (compatible_dilations s h z) x t i).symm.trans
    ((Indices.stable s o).into.scale z _).symm

private theorem natural {x y : J} {f : x ⟶ y} (hf : Active f) (t) :
    r.read y (atMap X.toChargedSystem hf true t) =
      sumFibers ((SlotSystem.slots J).targetSlot hf) (r.read x t) := by
  let fi := Fintype.ofFinite (Slot x)
  let : Fintype ((SlotSystem.slots J).slotsAt x) := fi
  funext i
  rw [sumFibers_apply]
  refine (r.map hf t i).trans ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases e : (SlotSystem.slots J).targetSlot hf j = i
  · rw [ite_eq_left e, ite_eq_left e]; simp
  · rw [ite_eq_right e, ite_eq_right e]

private theorem left {x a b : J} {f : x ⟶ a} {g : x ⟶ b}
    (c : Cuts f g) (t) :
    TensorProduct.map (r.read a) (s.evaluateUnit b)
      (splitMap X.toChargedSystem c .left t) =
      pullIndices ((SlotSystem.slots J).sourceSlot c.fst) (r.read x t) ⊗ₜ[ℂ] (1 : ℂ) := by
  revert t
  refine MarkedTensor.induction s h c (by simp)
    (fun _ _ u v => by simp only [map_add, u, v, TensorProduct.add_tmul]) ?_ ?_
  · intro t φ
    have e : pullIndices ((SlotSystem.slots J).sourceSlot c.fst)
        (r.read x (MarkedTensor.join s h c t φ)) = ev 1 φ • r.read a t :=
      funext fun i => r.fst c t φ i
    rw [MarkedTensor.left, TensorProduct.map_tmul, s.evaluateUnit_coordinateEquiv, e,
      TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  · intro t φ
    have e : pullIndices ((SlotSystem.slots J).sourceSlot c.fst)
        (r.read x (MarkedTensor.join s h c.flip t φ)) = 0 :=
      funext fun i => r.snd c.flip t φ i
    rw [MarkedTensor.left_rev, e, map_zero, TensorProduct.zero_tmul]

def ofReading (d : Morita.VanishesBelow (X.obj o true) 2) : MarkedChart s where
  markedRep := disk s h o d
  read := r.read
  inducedAction := r.equivariantExtension
  grade := grade r d
  natural := Indices.natural r
  left := left r

end Indices

open OAI.Geometry.ExoticSphere.Holonomy

variable {X : ChargedSystem.Doubled (SlotSystem.slots (AtlasContexts diskAtlas)) S.O}

theorem reparam_sourceSlot (x : ActiveCat (AtlasContexts diskAtlas)) (P)
    (f : P ⟶ AtlasContexts.prism x.underlying) :
    (SlotSystem.slots (AtlasContexts diskAtlas)).targetSlot
      (AtlasContexts.reparametrize x f).active = id := by
  funext i
  apply Option.some.inj
  rw [← (SlotSystem.slots (AtlasContexts diskAtlas)).loc_active]
  exact (AtlasContexts.wire_eq_some_iff_hits (AtlasContexts.step x.underlying f) i i).mpr rfl

theorem markedChartAt (s : UnmarkedCoordinates S X) (h : X.Segal)
    (stride : ∀ (x : ActiveCat (AtlasContexts diskAtlas)) P (f : P ⟶
          AtlasContexts.prism x.underlying),
      CochainMap.QuasiIso (X.map (AtlasContexts.reparametrize x f).active true))
    (o : AtlasContexts diskAtlas) (ho : Unique (Slot o))
    (depth : Morita.VanishesBelow (X.obj o true) 2) :
    Nonempty (MarkedChart s) := by
  have stable : (Indices.markedSystem s h).DiskStable :=
    fun x P f => (quasi_iff_total _).mp (stride x P f)
  obtain ⟨p, hp⟩ := diskAssembly _ stable
  obtain ⟨r⟩ := hp (Indices.linear s h) o ho
  exact ⟨Indices.ofReading r depth⟩

theorem markedChart (s : UnmarkedCoordinates S X) (h : X.Segal)
    (depth : ∀ x, Morita.VanishesBelow (X.obj x true) 2)
    (stride : ∀ x P (f : P ⟶ AtlasContexts.prism x.underlying),
      CochainMap.QuasiIso (X.map (AtlasContexts.reparametrize x f).active true)) :
    Nonempty (MarkedChart s) :=
  markedChartAt s h stride (AtlasContexts.one Topology.Prism.unit ())
    (inferInstanceAs (Unique (Fin 1))) (depth _)

end

end OAI.RepresentationTheory.Graded.ChargeTruncation
