module

public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Maschke

/-!
# Regular representations

* Invariant subspaces and complement criterion for semisimplicity.
* Regularity of operations; bridge with regular homomorphisms to GL.
* Linear reductivity: image, fixed points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Function Matrix Module Representation

/-! ## Abstract representations -/

section Abstract

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    {P Q : Submodule k V}

/-- Stability predicate of a `Subrepresentation`. -/
def RepStable (ρ : Representation k G V) (P : Submodule k V) : Prop :=
  ∀ g, ∀ ⦃v⦄, v ∈ P → ρ g v ∈ P

theorem RepStable.le_comap (h : RepStable ρ P) (g : G) :
    P ≤ P.comap (ρ g) :=
  fun _ hv => h g hv

def RepStable.subrep (h : RepStable ρ P) : Subrepresentation ρ := ⟨P, h⟩

theorem repStable_subrep (S : Subrepresentation ρ) : RepStable ρ S.toSubmodule :=
  S.apply_mem_toSubmodule

theorem RepStable.comp (h : RepStable ρ P) {H : Type*} [Monoid H] (f : H →* G) :
    RepStable (ρ.comp f) P :=
  fun g => h (f g)

theorem repStable_bot (ρ : Representation k G V) : RepStable ρ ⊥ := by simp [RepStable]
theorem repStable_top (ρ : Representation k G V) : RepStable ρ ⊤ := fun _ _ _ => trivial

theorem RepStable.inf (h : RepStable ρ P) (h' : RepStable ρ Q) :
    RepStable ρ (P ⊓ Q) :=
  fun g _ hv => ⟨h g hv.1, h' g hv.2⟩

theorem RepStable.sup (h : RepStable ρ P) (h' : RepStable ρ Q) :
    RepStable ρ (P ⊔ Q) :=
  repStable_subrep (h.subrep ⊔ h'.subrep)

theorem RepStable.map (h : RepStable ρ P) (f : V →ₗ[k] W)
    (hf : ∀ g v, f (ρ g v) = σ g (f v)) : RepStable σ (P.map f) := by
  rintro g _ ⟨v, hv, rfl⟩
  exact ⟨_, h g hv, hf g v⟩

theorem RepStable.comap (h : RepStable ρ P) (f : W →ₗ[k] V)
    (hf : ∀ g w, f (σ g w) = ρ g (f w)) : RepStable σ (P.comap f) := by
  intro g w hw
  rw [Submodule.mem_comap, hf]
  exact h g hw

theorem subrep_isCompl {A B : Subrepresentation ρ} :
    IsCompl A B ↔ IsCompl A.toSubmodule B.toSubmodule := by
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff]
  rw [← Subrepresentation.toSubmodule_injective.eq_iff,
      ← Subrepresentation.toSubmodule_injective.eq_iff (a := A ⊔ B)]
  rfl

theorem ssRep_iff :
    ρ.IsSemisimpleRepresentation ↔
      ∀ P : Submodule k V, RepStable ρ P → ∃ Q, RepStable ρ Q ∧ IsCompl P Q := by
  refine ⟨fun h P hp => ?_, fun h => ⟨fun A => ?_⟩⟩
  · obtain ⟨B, hb⟩ := h.exists_isCompl hp.subrep
    exact ⟨_, repStable_subrep B, subrep_isCompl.mp hb⟩
  · obtain ⟨Q, hq, hc⟩ := h _ (repStable_subrep A)
    exact ⟨hq.subrep, subrep_isCompl.mpr hc⟩

theorem RepStable.exists_isCompl (hp : RepStable ρ P) (h : ρ.IsSemisimpleRepresentation) :
    ∃ Q, RepStable ρ Q ∧ IsCompl P Q :=
  ssRep_iff.mp h P hp

theorem RepStable.projection_apply (hp : RepStable ρ P) (hq : RepStable ρ Q)
    (hc : IsCompl P Q) (g : G) (v : V) :
    P.projection Q hc (ρ g v) = ρ g (P.projection Q hc v) := by
  suffices Commute (P.projection Q hc) (ρ g) from DFunLike.congr_fun this.eq v
  rw [LinearMap.IsIdempotentElem.commute_iff (Submodule.isIdempotentElem_projection hc),
    Submodule.range_projection, Submodule.ker_projection]
  exact ⟨hp g, hq g⟩

theorem isProj_projection (hc : IsCompl P Q) : LinearMap.IsProj P (P.projection Q hc) :=
  ⟨Submodule.projection_apply_mem hc, fun _ hv => Submodule.projection_apply_of_mem_left hc hv⟩

theorem RepStable.exists_proj (hp : RepStable ρ P) (h : ρ.IsSemisimpleRepresentation) :
    ∃ p : End k V, LinearMap.IsProj P p ∧ ∀ g v, p (ρ g v) = ρ g (p v) := by
  obtain ⟨Q, hq, hc⟩ := hp.exists_isCompl h
  exact ⟨_, isProj_projection hc, hp.projection_apply hq hc⟩

theorem ssRep_iff_proj :
    ρ.IsSemisimpleRepresentation ↔
      ∀ P : Submodule k V, RepStable ρ P →
        ∃ p : End k V, LinearMap.IsProj P p ∧ ∀ g v, p (ρ g v) = ρ g (p v) := by
  refine ⟨fun h _ hp => hp.exists_proj h, fun h => ssRep_iff.mpr fun P hp => ?_⟩
  obtain ⟨p, hP, he⟩ := h P hp
  exact ⟨_, (repStable_bot ρ).comap p he, hP.isCompl⟩

theorem ssRep_exists_fixed_mod (h : ρ.IsSemisimpleRepresentation)
    (hp : RepStable ρ P) (v : V) (hv : ∀ g, ρ g v - v ∈ P) :
    ∃ w : V, w - v ∈ P ∧ ∀ g, ρ g w = w := by
  obtain ⟨p, hP, he⟩ := hp.exists_proj h
  refine ⟨v - p v, ?_, fun g => ?_⟩
  · simpa using P.neg_mem (hP.map_mem v)
  · rw [map_sub, ← he, sub_eq_sub_iff_sub_eq_sub, ← map_sub, hP.map_id _ (hv g)]

theorem repStable_direction (s : AffineSubspace k V) (hne : (s : Set V).Nonempty)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) : RepStable ρ s.direction := by
  obtain ⟨v, hv⟩ := hne
  intro g w hw
  obtain ⟨u, hu, rfl⟩ := (AffineSubspace.mem_direction_iff_eq_vsub_right hv w).mp hw
  change ρ g (u - v) ∈ _
  rw [map_sub]
  exact AffineSubspace.vsub_mem_direction (hs g hu) (hs g hv)

theorem ssRep_exists_fixed_mem (h : ρ.IsSemisimpleRepresentation)
    (s : AffineSubspace k V) (hne : (s : Set V).Nonempty)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) :
    ∃ v ∈ s, ∀ g, ρ g v = v := by
  have hd := repStable_direction s hne hs
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw, he⟩ := ssRep_exists_fixed_mod h hd v fun g =>
    AffineSubspace.vsub_mem_direction (hs g hv) hv
  exact ⟨w, (AffineSubspace.vsub_right_mem_direction_iff_mem hv w).mp hw, he⟩

open scoped MonoidAlgebra

theorem ssRep_of_injective (hσ : σ.IsSemisimpleRepresentation)
    (f : V →ₗ[k] W) (hf : Injective f) (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    ρ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hσ ⊢
  exact .of_injective (IntertwiningMap.equivLinearMapAsModule ρ σ ⟨f, fun g => LinearMap.ext (he g)⟩) hf

theorem ssRep_of_surjective (hρ : ρ.IsSemisimpleRepresentation)
    (f : V →ₗ[k] W) (hf : Surjective f) (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    σ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ ⊢
  exact .of_surjective (IntertwiningMap.equivLinearMapAsModule ρ σ ⟨f, fun g => LinearMap.ext (he g)⟩) hf

theorem ssRep_sub (h : ρ.IsSemisimpleRepresentation)
    (P : Submodule k V) (hp : RepStable ρ P) :
    (ρ.subrepresentation P hp.le_comap).IsSemisimpleRepresentation :=
  ssRep_of_injective h P.subtype P.subtype_injective fun _ _ => rfl

theorem ssRep_quotient (h : ρ.IsSemisimpleRepresentation)
    (P : Submodule k V) (hp : RepStable ρ P) :
    (ρ.quotient P hp.le_comap).IsSemisimpleRepresentation :=
  ssRep_of_surjective h P.mkQ P.mkQ_surjective fun _ _ => rfl

theorem ssRep_of_iSup {ι : Type*} (P : ι → Submodule k V)
    (hp : ∀ i, RepStable ρ (P i))
    (hs : ∀ i, (ρ.subrepresentation (P i) (hp i).le_comap).IsSemisimpleRepresentation)
    (ht : ⨆ i, P i = ⊤) :
    ρ.IsSemisimpleRepresentation := by
  let τ i := ρ.subrepresentation (P i) (hp i).le_comap
  let f i := IntertwiningMap.equivLinearMapAsModule (τ i) ρ
    ⟨(P i).subtype, fun _ => LinearMap.ext fun _ => rfl⟩
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  apply isSemisimpleModule_of_isSemisimpleModule_submodule' (p := fun i => LinearMap.range (f i))
  · intro i
    have := ((τ i).isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.mp (hs i))
    exact IsSemisimpleModule.range _
  · rw [eq_top_iff]
    intro v _
    let M := ⨆ i, LinearMap.range (f i)
    let N := (Subrepresentation.ofSubmodule' M).toSubmodule
    have : ⊤ ≤ N := by
      rw [← ht]
      exact iSup_le fun i x hx => (le_iSup (fun i => LinearMap.range (f i)) i) ⟨⟨x, hx⟩, rfl⟩
    exact @this v trivial

theorem ssRep_prod (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation) :
    (ρ.prod σ).IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ ⊢
  let f := IntertwiningMap.equivLinearMapAsModule _ _ (IntertwiningMap.inl k ρ σ)
  let g := IntertwiningMap.equivLinearMapAsModule _ _ (IntertwiningMap.inr k ρ σ)
  have ht : LinearMap.range f ⊔ LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨v, w⟩ _
    exact Submodule.mem_sup.mpr ⟨f v, ⟨_, rfl⟩, g w, ⟨_, rfl⟩, Prod.ext (add_zero _) (zero_add _)⟩
  have := IsSemisimpleModule.sup (IsSemisimpleModule.range f) (IsSemisimpleModule.range g)
  rw [ht] at this
  exact Submodule.topEquiv.isSemisimpleModule_iff.mp this

theorem ssRep_of_scalar (h : ∀ g, ∃ a : k, ∀ v, ρ g v = a • v) :
    ρ.IsSemisimpleRepresentation := by
  refine ssRep_iff.mpr fun P _ => ?_
  obtain ⟨Q, hc⟩ := exists_isCompl P
  refine ⟨Q, fun g v hv => ?_, hc⟩
  obtain ⟨a, ha⟩ := h g
  rw [ha]
  exact Q.smul_mem a hv

theorem ssRep_congr (e : Representation.Equiv ρ σ) :
    ρ.IsSemisimpleRepresentation ↔ σ.IsSemisimpleRepresentation :=
  ⟨fun h => ssRep_of_surjective h e.toLinearMap (EquivLike.surjective e) e.isIntertwining,
   fun h => ssRep_of_injective h e.toLinearMap (EquivLike.injective e) e.isIntertwining⟩

theorem ssRep_iff_of_repStable_iff {H : Type*} [Monoid H] {τ : Representation k H V}
    (he : ∀ P, RepStable ρ P ↔ RepStable τ P) :
    ρ.IsSemisimpleRepresentation ↔ τ.IsSemisimpleRepresentation := by
  simp only [ssRep_iff, he]

theorem ssRep_comp_of_surjective {H : Type*} [Monoid H] (f : H →* G) (hf : Surjective f) :
    (show Representation k H V from ρ.comp f).IsSemisimpleRepresentation ↔
      ρ.IsSemisimpleRepresentation :=
  ssRep_iff_of_repStable_iff fun _ => ⟨fun h g => by obtain ⟨x, rfl⟩ := hf g; exact h x,
    fun h => h.comp f⟩

end Abstract

section Matrix

variable {k G V n : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [Fintype n] [DecidableEq n]

def repMatrixEquiv (ρ : Representation k G V) (b : Basis n k V) :
    Representation.Equiv ρ (toRep (repMatrix ρ b)) :=
  .mk b.equivFun fun g => LinearMap.ext fun v => (toRep_repMatrix ρ b g v).symm

theorem ssRep_taut_range (f : G →* GL n k) :
    (tautRep f.range).IsSemisimpleRepresentation ↔
      (toRep f).IsSemisimpleRepresentation :=
  (ssRep_comp_of_surjective f.rangeRestrict f.rangeRestrict_surjective).symm

theorem ssRep_taut_repMatrix (ρ : Representation k G V) (b : Basis n k V) :
    (tautRep (repMatrix ρ b).range).IsSemisimpleRepresentation ↔
      ρ.IsSemisimpleRepresentation :=
  (ssRep_taut_range _).trans (ssRep_congr (repMatrixEquiv ρ b)).symm

theorem repMatrix_eq_iff (ρ : Representation k G V) (b : Basis n k V) (g h : G) :
    repMatrix ρ b g = repMatrix ρ b h ↔ ρ g = ρ h := by
  rw [Units.ext_iff, repMatrix_val, repMatrix_val, EmbeddingLike.apply_eq_iff_eq]

theorem repMatrix_eq_one (ρ : Representation k G V) (b : Basis n k V) (g : G) :
    repMatrix ρ b g = 1 ↔ ρ g = 1 := by
  simpa only [map_one] using repMatrix_eq_iff ρ b g 1

theorem toRep_eq_iff (f : G →* GL n k) (g h : G) :
    toRep f g = toRep f h ↔ f g = f h :=
  (toLinAlgEquiv'.injective.eq_iff).trans Units.ext_iff.symm

theorem tautRep_injective (H : Subgroup (GL n k)) : Injective (tautRep H) :=
  fun _ _ he => Subtype.ext ((toRep_eq_iff H.subtype _ _).mp he)

end Matrix

variable {X Y : Type} [Preaffine X] [Preaffine Y]
  {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  {n : Type} [Fintype n] [DecidableEq n]

/-! ## Closedness -/

theorem VRegular.zClosed_eq {f g : X → V} (hf : VRegular f) (hg : VRegular g) :
    ZClosed {x | f x = g x} := by
  have he (x) : f x = g x ↔ ∀ l : Dual ℂ V, l (f x) = l (g x) :=
    ⟨fun h l => congrArg l h, ext_by_dual⟩
  simp_rw [he]
  exact zClosed_setOf_forall fun l => (hf l).zClosed_eq (hg l)

theorem VRegular.zClosed_mem {f : X → V} (hf : VRegular f) (P : Submodule ℂ V) :
    ZClosed {x | f x ∈ P} := by
  simp_rw [← Submodule.Quotient.mk_eq_zero P]
  exact (hf.map P.mkQ).zClosed_eq vRegular_const

theorem VRegular.zClosed_affine {f : X → V} (hf : VRegular f)
    (s : AffineSubspace ℂ V) : ZClosed {x | f x ∈ s} := by
  by_cases h : ∃ v, v ∈ s
  · obtain ⟨v, hv⟩ := h
    simp_rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hv]
    exact (hf.sub vRegular_const).zClosed_mem _
  · push Not at h
    simp [h]

/-! ## Regularity -/

section Monoid

variable [Monoid X] [Monoid Y] {ρ : Representation ℂ X V} {σ : Representation ℂ X W}

theorem coeffRegular_iff : CoeffRegular ρ ↔ ∀ v, VRegular fun g => ρ g v := Iff.rfl

theorem coeffRegular_iff_vRegular [FiniteDimensional ℂ V] :
    CoeffRegular ρ ↔ VRegular ρ :=
  vRegular_linearMap.symm

namespace CoeffRegular

theorem orbit (h : CoeffRegular ρ) (v : V) : VRegular fun g => ρ g v := h v

theorem vRegular [FiniteDimensional ℂ V] (h : CoeffRegular ρ) :
    VRegular ρ :=
  coeffRegular_iff_vRegular.mp h

theorem zClosed_ker (h : CoeffRegular ρ) :
    ZClosed {g | ρ g = 1} := by
  simp_rw [LinearMap.ext_iff]
  exact zClosed_setOf_forall fun v => (h.orbit v).zClosed_eq vRegular_const

theorem comp (h : CoeffRegular ρ) {f : Y →* X} (hf : Regular f) :
    CoeffRegular (ρ.comp f) :=
  fun v => (h.orbit v).comp hf

theorem of_injective (h : CoeffRegular σ)
    (f : V →ₗ[ℂ] W) (hf : Injective f) (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    CoeffRegular ρ :=
  coeffRegular_iff.mpr fun v =>
    VRegular.of_map f hf ((h.orbit (f v)).congr fun g => (he g v).symm)

theorem of_surjective (h : CoeffRegular ρ)
    (f : V →ₗ[ℂ] W) (hf : Surjective f) (he : ∀ g v, f (ρ g v) = σ g (f v)) :
    CoeffRegular σ := by
  intro w
  obtain ⟨v, rfl⟩ := hf w
  exact ((h.orbit v).map f).congr fun g => he g v

theorem sub (h : CoeffRegular ρ) (P : Submodule ℂ V) (hp : RepStable ρ P) :
    CoeffRegular (ρ.subrepresentation P hp.le_comap) :=
  h.of_injective P.subtype P.subtype_injective fun _ _ => rfl

theorem subrep (h : CoeffRegular ρ) (S : Subrepresentation ρ) :
    CoeffRegular S.toRepresentation :=
  h.sub S.toSubmodule (repStable_subrep S)

theorem quotient (h : CoeffRegular ρ) (P : Submodule ℂ V) (hp : RepStable ρ P) :
    CoeffRegular (ρ.quotient P hp.le_comap) :=
  h.of_surjective P.mkQ P.mkQ_surjective fun _ _ => rfl

theorem equiv (h : CoeffRegular ρ) (e : Representation.Equiv ρ σ) :
    CoeffRegular σ :=
  h.of_surjective e.toLinearMap (EquivLike.surjective e) e.isIntertwining

theorem prod (hρ : CoeffRegular ρ) (hσ : CoeffRegular σ) :
    CoeffRegular (ρ.prod σ) :=
  fun x => (hρ.orbit x.1).prod (hσ.orbit x.2)

theorem tprod [FiniteDimensional ℂ V] (hρ : CoeffRegular ρ) (hσ : CoeffRegular σ) :
    CoeffRegular (ρ.tprod σ) := by
  rw [coeffRegular_iff]
  intro x
  induction x with
  | add x y hx hy => simp_rw [map_add]; exact hx.add hy
  | tmul v w =>
    simp_rw [tprod_apply, _root_.TensorProduct.map_tmul]
    exact (hρ.orbit v).bilinear (hσ.orbit w) (_root_.TensorProduct.mk ℂ V W)

end CoeffRegular

theorem coeffRegular_trivial : CoeffRegular (Representation.trivial ℂ X V) :=
  fun _ => vRegular_const

omit [Preaffine Y]
theorem CoeffRegular.repStable_comp_of_dense (h : CoeffRegular ρ) (f : Y →* X)
    (hd : zClosure (Set.range f) = Set.univ) (P : Submodule ℂ V) :
    RepStable (ρ.comp f) P ↔ RepStable ρ P := by
  refine ⟨fun hp g v hv => ?_, fun hp => hp.comp f⟩
  have hg : g ∈ zClosure (Set.range f) := hd.symm ▸ Set.mem_univ _
  exact zClosure_minimal (Set.range_subset_iff.mpr fun y => hp y hv)
    ((h.orbit v).zClosed_mem P) hg

theorem CoeffRegular.ssRep_comp_of_dense (h : CoeffRegular ρ) (f : Y →* X)
    (hd : zClosure (Set.range f) = Set.univ) :
    Representation.IsSemisimpleRepresentation (ρ.comp f) ↔ ρ.IsSemisimpleRepresentation :=
  ssRep_iff_of_repStable_iff (h.repStable_comp_of_dense f hd)

theorem coeffRegular_toRep (f : X →* GL n ℂ) :
    CoeffRegular (toRep f) ↔ Regular fun g => (f g).val := by
  rw [coeffRegular_iff_vRegular, ← vRegular_matrix]
  exact ⟨VRegular.of_map Matrix.toLin'.toLinearMap Matrix.toLin'.injective,
    fun h => h.map Matrix.toLin'.toLinearMap⟩

theorem Regular.coeff_toRep {f : X →* GL n ℂ} (hf : Regular f) :
    CoeffRegular (toRep f) :=
  (coeffRegular_toRep _).mpr hf.units_val

theorem coeffRegular_taut (G : Subgroup (GL n ℂ)) : CoeffRegular (tautRep G) :=
  (regular_subgroup_subtype G).coeff_toRep

end Monoid

section Group

variable [Group X] [RegularInv X] {ρ : Representation ℂ X V} {σ : Representation ℂ X W}

theorem CoeffRegular.linHom [FiniteDimensional ℂ V]
    (hρ : CoeffRegular ρ) (hσ : CoeffRegular σ) :
    CoeffRegular (ρ.linHom σ) := by
  refine coeffRegular_iff.mpr fun f => vRegular_linearMap.mpr fun v => ?_
  exact VRegular.apply (L := fun g => (σ g).comp f) (fun x => hσ.orbit (f x))
    ((hρ.orbit v).comp regular_inv)

theorem CoeffRegular.dual [FiniteDimensional ℂ V] (h : CoeffRegular ρ) :
    CoeffRegular ρ.dual :=
  h.linHom coeffRegular_trivial

theorem regular_units_hom_iff {A : Type} [Monoid A] [Preaffine A] (f : X →* Aˣ) :
    Regular f ↔ Regular fun g => (f g).val := by
  refine ⟨Regular.units_val, fun h => regular_units_iff.mpr ⟨h, ?_⟩⟩
  exact (h.comp regular_inv).congr fun g => congrArg Units.val (map_inv f g)

theorem regular_iff_coeff_toRep (f : X →* GL n ℂ) :
    Regular f ↔ CoeffRegular (toRep f) := by
  rw [regular_units_hom_iff, coeffRegular_toRep]

theorem regular_repMatrix_iff (b : Basis n ℂ V) :
    Regular (repMatrix ρ b) ↔ CoeffRegular ρ := by
  rw [regular_iff_coeff_toRep]
  exact ⟨fun h => h.equiv (repMatrixEquiv _ _).symm, fun h => h.equiv (repMatrixEquiv _ _)⟩

theorem CoeffRegular.regular_repMatrix (h : CoeffRegular ρ) (b : Basis n ℂ V) :
    Regular (repMatrix ρ b) :=
  (regular_repMatrix_iff b).mpr h

end Group

/-! ## Linear reductivity -/

variable [Group X] [Group Y]

theorem reductive_of_finite (X : Type) [Group X] [Preaffine X] [Finite X] :
    Reductive X := by
  intro _ _ _ _ ρ _
  infer_instance

namespace Reductive

theorem of_dense (h : Reductive X) (f : X →* Y) (hf : Regular f)
    (hd : zClosure (Set.range f) = Set.univ) :
    Reductive Y := by
  intro _ _ _ _ _ hr
  rw [← hr.ssRep_comp_of_dense f hd]
  exact h _ (hr.comp hf)

theorem of_surjective (h : Reductive X) (f : X →* Y) (hf : Regular f) (hs : Surjective f) :
    Reductive Y :=
  h.of_dense f hf (by rw [hs.range_eq]; simp)

theorem range (h : Reductive X) (f : X →* Y) (hf : Regular f) :
    Reductive f.range :=
  h.of_surjective f.rangeRestrict (regular_subtype_iff.mpr hf) f.rangeRestrict_surjective

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ X V}

/-- Works also with larger universe representations. -/
theorem ssRep (h : Reductive X) (hr : CoeffRegular ρ) :
    ρ.IsSemisimpleRepresentation := by
  let e := repMatrixEquiv ρ (finBasis ℂ V)
  exact (ssRep_congr e).mpr (h _ (hr.equiv e))

theorem exists_isCompl (h : Reductive X) (hr : CoeffRegular ρ)
    {P : Submodule ℂ V} (hp : RepStable ρ P) :
    ∃ Q, RepStable ρ Q ∧ IsCompl P Q :=
  hp.exists_isCompl (h.ssRep hr)

theorem exists_fixed_mod (h : Reductive X) (hr : CoeffRegular ρ)
    {P : Submodule ℂ V} (hp : RepStable ρ P) (v : V)
    (hv : ∀ g, ρ g v - v ∈ P) :
    ∃ w : V, w - v ∈ P ∧ ∀ g, ρ g w = w :=
  ssRep_exists_fixed_mod (h.ssRep hr) hp v hv

theorem exists_fixed_mem (h : Reductive X) (hr : CoeffRegular ρ)
    (s : AffineSubspace ℂ V) (hne : (s : Set V).Nonempty)
    (hs : ∀ g, Set.MapsTo (ρ g) s s) :
    ∃ x ∈ s, ∀ g, ρ g x = x :=
  ssRep_exists_fixed_mem (h.ssRep hr) s hne hs

end Reductive

/-- All projections onto `P` form a (nonempty) affine subspace of End. -/
def projAffine {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (P : Submodule k V) :
    AffineSubspace k (End k V) where
  carrier := {p | LinearMap.IsProj P p}
  smul_vsub_vadd_mem' := by
    intro c x y z hx hy hz
    change LinearMap.IsProj P _ at hx hy hz
    change LinearMap.IsProj P (c • (x - y) + z)
    refine ⟨fun v => P.add_mem (P.smul_mem c (P.sub_mem (hx.map_mem v) (hy.map_mem v))) (hz.map_mem v),
      fun v hv => ?_⟩
    simp [hx.map_id _ hv, hy.map_id _ hv, hz.map_id _ hv]

section

variable {k G A B : Type*} [Field k] [Group G] [AddCommGroup A] [AddCommGroup B]
  [Module k A] [Module k B] {ρ : Representation k G A} {σ : Representation k G B}

theorem projAffine_nonempty (P : Submodule k A) :
    (projAffine P : Set (End k A)).Nonempty := by
  obtain ⟨Q, hc⟩ := exists_isCompl P
  exact ⟨_, isProj_projection hc⟩

theorem RepStable.mapsTo_projAffine {P : Submodule k A}
    (hp : RepStable ρ P) (g : G) :
    Set.MapsTo (ρ.linHom ρ g) (projAffine P) (projAffine P) := by
  intro p hs
  change LinearMap.IsProj P p at hs
  refine ⟨fun v => hp g (hs.map_mem _), fun v hv => ?_⟩
  change ρ g (p (ρ g⁻¹ v)) = v
  rw [hs.map_id _ (hp g⁻¹ hv), self_inv_apply]

theorem linHom_fixed (p : A →ₗ[k] B) (g : G) :
    ρ.linHom σ g p = p ↔ ∀ v, p (ρ g v) = σ g (p v) := by
  simp only [linHom_apply, LinearMap.ext_iff, LinearMap.comp_apply]
  constructor
  · intro h v
    rw [← h, inv_self_apply]
  · intro h v
    rw [← h, self_inv_apply]

end

theorem reductive_of_fixed [RegularInv X]
    (h : ∀ (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      (ρ : Representation ℂ X A), CoeffRegular ρ →
      ∀ s : AffineSubspace ℂ A, (s : Set A).Nonempty →
        (∀ g, Set.MapsTo (ρ g) s s) → ∃ v ∈ s, ∀ g, ρ g v = v) :
    Reductive X := by
  intro A _ _ _ ρ hr
  refine ssRep_iff_proj.mpr fun P hp => ?_
  obtain ⟨p, hs, he⟩ := h _ _ (hr.linHom hr) (projAffine P) (projAffine_nonempty P)
    hp.mapsTo_projAffine
  exact ⟨p, hs, fun g => (linHom_fixed p g).mp (he g)⟩

theorem reductive_of_fixed_mod [RegularInv X]
    (h : ∀ (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      (ρ : Representation ℂ X A), CoeffRegular ρ →
      ∀ P : Submodule ℂ A, RepStable ρ P →
        ∀ v, (∀ g, ρ g v - v ∈ P) → ∃ w, w - v ∈ P ∧ ∀ g, ρ g w = w) :
    Reductive X := by
  refine reductive_of_fixed fun A _ _ _ ρ hr s hne hs => ?_
  have hd := repStable_direction s hne hs
  obtain ⟨v, hv⟩ := hne
  obtain ⟨w, hw, he⟩ := h _ ρ hr _ hd v fun g =>
    AffineSubspace.vsub_mem_direction (hs g hv) hv
  exact ⟨w, (AffineSubspace.vsub_right_mem_direction_iff_mem hv w).mp hw, he⟩

theorem Reductive.prod [RegularInv X] [RegularInv Y] (hx : Reductive X) (hy : Reductive Y) :
    Reductive (X × Y) := by
  refine reductive_of_fixed fun A _ _ _ ρ hr s hne hs => ?_
  let t : AffineSubspace ℂ A := {
    carrier := {v | v ∈ s ∧ ∀ g, ρ (g, 1) v = v}
    smul_vsub_vadd_mem' := by
      rintro c x y z ⟨hx, ex⟩ ⟨hy, ey⟩ ⟨hz, ez⟩
      refine ⟨s.smul_vsub_vadd_mem c hx hy hz, fun g => ?_⟩
      change ρ (g, 1) (c • (x - y) + z) = _
      rw [map_add, map_smul, map_sub, ex, ey, ez]
      rfl }
  have ht : (t : Set A).Nonempty :=
    hx.exists_fixed_mem (hr.comp regular_monoidHom_inl) s hne (fun g => hs (g, 1))
  have hm (h : Y) : Set.MapsTo (ρ (1, h)) t t := by
    rintro v ⟨hv, ev⟩
    refine ⟨hs _ hv, fun g => ?_⟩
    have he : ((g, 1) : X × Y) * (1, h) = (1, h) * (g, 1) := by simp
    rw [← End.mul_apply, ← map_mul, he, map_mul, End.mul_apply, ev]
  obtain ⟨v, ⟨hv, e1⟩, e2⟩ := hy.exists_fixed_mem (hr.comp regular_monoidHom_inr) t ht hm
  refine ⟨v, hv, ?_⟩
  rintro ⟨g, h⟩
  simpa using (show ρ ((1, h) * (g, 1)) v = v from by rw [map_mul, End.mul_apply, e1]; exact e2 h)

/-- Criterion reducing fixed points to dimension reduction. -/
theorem reductive_of_cut [RegularInv X]
    (h : ∀ (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      (ρ : Representation ℂ X A), CoeffRegular ρ →
      ∀ s : AffineSubspace ℂ A, (s : Set A).Nonempty →
        (∀ g, Set.MapsTo (ρ g) s s) →
        (∃ v ∈ s, ∀ g, ρ g v = v) ∨
        ∃ P : Submodule ℂ A, RepStable ρ P ∧ P ≠ ⊤ ∧ ∃ v ∈ P, v ∈ s) :
    Reductive X := by
  refine reductive_of_fixed fun A _ _ _ ρ hr s hne hs => ?_
  induction hd : finrank ℂ A using Nat.strong_induction_on generalizing A with
  | h d ih =>
    rcases h A ρ hr s hne hs with hfix | ⟨P, hp, hlt, v, hv, hvs⟩
    · exact hfix
    · obtain ⟨w, hw, he⟩ := ih _ ((Submodule.finrank_lt hlt).trans_eq hd) P _ _ inferInstance _
        (hr.sub P hp) (s.comap P.subtype.toAffineMap) ⟨⟨v, hv⟩, hvs⟩
        (fun g _ hx => hs g hx) rfl
      exact ⟨w, hw, fun g => congrArg Subtype.val (he g)⟩

omit [Preaffine X] in
theorem cut_of_end [FiniteDimensional ℂ V] {ρ : Representation ℂ X V}
    (s : AffineSubspace ℂ V) (hne : (s : Set V).Nonempty)
    (C : End ℂ V) (hc : ∀ g, Commute C (ρ g)) (hs : ∀ v ∈ s, C v ∈ s.direction)
    (μ : ℂ) (hμ : μ ≠ 0) (v : V) (hv : v ≠ 0) (he : C v = μ • v) :
    ∃ P : Submodule ℂ V, RepStable ρ P ∧ P ≠ ⊤ ∧ ∃ w ∈ P, w ∈ s := by
  let f : End ℂ V := 1 - μ⁻¹ • C
  obtain ⟨x, hx⟩ := hne
  refine ⟨LinearMap.range f, ?_, ?_, f x, ⟨x, rfl⟩, ?_⟩
  · rintro g _ ⟨y, rfl⟩
    have : Commute f (ρ g) := (Commute.one_left _).sub_left ((hc g).smul_left _)
    exact ⟨ρ g y, DFunLike.congr_fun this.eq y⟩
  · intro h
    apply hv
    apply LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h)
    simp [f, he, hμ]
  · rw [← AffineSubspace.vsub_left_mem_direction_iff_mem hx]
    change x - (x - μ⁻¹ • C x) ∈ _
    rw [sub_sub_cancel]
    exact s.direction.smul_mem _ (hs x hx)

end OAI.NumberTheory.Transcendence.Groups
