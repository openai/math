module

public import OAI.NumberTheory.Langlands.SmRep.InductionDefs
public import OAI.NumberTheory.Langlands.SmRep.Hom
public import OAI.NumberTheory.Langlands.SmRep.Iso
public import OAI.NumberTheory.Langlands.SmRep.Fixed

/-!
# Basic properties of induction

Adjunction with restriction (`indEquiv`), functoriality.
For open or closed subgroup embeddings; here we can take arbitrary
continuous homomorphisms.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open Set

/-- Boundedness modulo the subgroup on the left. -/
def BoundedMod (f : H →ₜ* G) (S : Set G) : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g ∈ S, ∃ h, ∃ x ∈ C, g = f h * x

def IsCocompact (f : H →ₜ* G) : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g, ∃ h, ∃ x ∈ C, g = f h * x

variable {π σ : SmRep H} {τ : SmRep G}
variable {f : H →ₜ* G} {S T : Set G}

lemma BoundedMod.mono (h : BoundedMod f S) (h' : T ⊆ S) : BoundedMod f T :=
  let ⟨C,hC,h⟩ := h
  ⟨C,hC,fun g hg => h g (h' hg)⟩

lemma IsCocompact.boundedMod (h : IsCocompact f) (S : Set G) : BoundedMod f S :=
  let ⟨C,hC,h⟩ := h
  ⟨C,hC,fun g _ => h g⟩

lemma IsCocompact.of_surjective (hf : Function.Surjective f) : IsCocompact f := by
  refine ⟨{1}, isCompact_singleton, ?_⟩
  intro g
  obtain ⟨h,rfl⟩ := hf g
  exact ⟨h,1,rfl,(mul_one _).symm⟩

lemma BoundedMod.closed (h : BoundedMod f S) (hc : IsClosed S)
    (hs : ∀ h g, g ∈ S → f h * g ∈ S) :
    ∃ C ⊆ S, IsCompact C ∧ ∀ g ∈ S, ∃ h, ∃ x ∈ C, g = f h * x := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C ∩ S, inter_subset_right, hC.inter_right hc, ?_⟩
  intro g hg
  obtain ⟨h,x,hx,rfl⟩ := h g hg
  exact ⟨h,x,⟨hx, by simpa using hs h⁻¹ _ hg⟩, rfl⟩

variable [IsTopologicalGroup G]

lemma mem_compactSub (v : π.ind f) :
    v ∈ π.compactSub f ↔ BoundedMod f {g | π.evalInd f g v ≠ 0} := Iff.rfl

lemma boundedMod_cind (v : π.cind f) : BoundedMod f {g | π.evalCind f g v ≠ 0} :=
  π.compact_cind f v

lemma cindToInd_injective : Function.Injective (π.cindToInd f) := fun _ _ => Subtype.ext

@[simp] lemma evalInd_cindToInd (v : π.cind f) (g : G) :
    π.evalInd f g (π.cindToInd f v) = π.evalCind f g v := rfl

def cindIsoInd (π : SmRep H) (hf : IsCocompact f) : (π.cind f).Iso (π.ind f) :=
  (π.cindToInd f).ofBijective
    ⟨cindToInd_injective, fun v => ⟨⟨v, (mem_compactSub v).mpr (hf.boundedMod _)⟩, rfl⟩⟩

@[simp] lemma cindIsoInd_apply (hf : IsCocompact f) (v : π.cind f) :
    π.cindIsoInd hf v = π.cindToInd f v := rfl

@[simp] lemma evalCind_symm_cindIsoInd (hf : IsCocompact f) (v : π.ind f) (g : G) :
    π.evalCind f g ((π.cindIsoInd hf).symm v) = π.evalInd f g v :=
  congrArg (π.evalInd f g) ((π.cindIsoInd hf).apply_symm_apply v)

variable (π f)

/-- Evaluation at the identity, as a morphism of H-representations. -/
def indEval : ((π.ind f).pull f).Hom π :=
  ⟨π.evalInd f 1, fun h v => by
    rw [pull_ρ, evalInd_ρ, one_mul]
    simpa using π.evalInd_mul f h 1 v⟩

def cindEval : ((π.cind f).pull f).Hom π :=
  ⟨π.evalCind f 1, fun h v => (π.indEval f).comm h v.1⟩

lemma indEval_apply (v : π.ind f) : π.indEval f v = π.evalInd f 1 v := rfl

lemma cindEval_apply (v : π.cind f) : π.cindEval f v = π.evalCind f 1 v := rfl

variable {π f}

def Hom.toInd (T : (τ.pull f).Hom π) : τ.Hom (π.ind f) where
  toFun x := π.mkInd f (fun g => T (τ.ρ g x))
    (fun h g => by rw [ρ_mul]; exact T.comm h _)
    ((τ.smooth x).mono fun k hk g => by rw [ρ_mul, hk])
  map_add' x y := π.ext_ind f fun g => by
    simp only [map_add, evalInd_mkInd]
  map_smul' c x := π.ext_ind f fun g => by
    simp only [map_smul, evalInd_mkInd, RingHom.id_apply]
  comm' g x := π.ext_ind f fun y => congrArg T (τ.ρ_mul y g x).symm

@[simp] lemma evalInd_toInd (T : (τ.pull f).Hom π) (g : G) (x : τ) :
    π.evalInd f g (T.toInd x) = T (τ.ρ g x) := rfl

/-- Smooth Frobenius reciprocity. -/
def indEquiv (π : SmRep H) (f : H →ₜ* G) (τ : SmRep G) :
    τ.Hom (π.ind f) ≃ₗ[ℂ] (τ.pull f).Hom π where
  toFun T :=
    { toLinearMap := π.evalInd f 1 ∘ₗ T.toLinearMap
      comm' := fun h x => by
        change π.evalInd f 1 (T (τ.ρ (f h) x)) = _
        rw [T.comm]
        exact (π.indEval f).comm h (T x) }
  invFun := Hom.toInd
  left_inv T := Hom.ext fun x => π.ext_ind f fun g => by
    change π.evalInd f 1 (T (τ.ρ g x)) = _
    rw [T.comm, evalInd_ρ, one_mul]
  right_inv T := Hom.ext fun x => by
    change T (τ.ρ 1 x) = _
    rw [ρ_one]
  map_add' T U := Hom.ext fun x => map_add (π.evalInd f 1) (T x) (U x)
  map_smul' c T := Hom.ext fun x => map_smul (π.evalInd f 1) c (T x)

lemma indEquiv_apply (T : τ.Hom (π.ind f)) (x : τ) :
    π.indEquiv f τ T x = π.evalInd f 1 (T x) := rfl

lemma indEquiv_symm_apply (T : (τ.pull f).Hom π) :
    (π.indEquiv f τ).symm T = T.toInd := rfl

def Hom.toCind (T : τ.Hom (π.ind f)) (h : ∀ x, T x ∈ π.compactSub f) :
    τ.Hom (π.cind f) where
  toLinearMap := T.toLinearMap.codRestrict (π.compactSub f).toSubmodule h
  comm' g x := Subtype.ext (T.comm g x)

@[simp] lemma cindToInd_toCind (T : τ.Hom (π.ind f)) (h) (x : τ) :
    π.cindToInd f (T.toCind h x) = T x := rfl

@[simp] lemma evalCind_toCind (T : τ.Hom (π.ind f)) (h) (x : τ) (g : G) :
    π.evalCind f g (T.toCind h x) = π.evalInd f g (T x) := rfl

variable (f)

def Hom.ind (T : π.Hom σ) : (π.ind f).Hom (σ.ind f) where
  toFun v := σ.mkInd f (fun g => T (π.evalInd f g v))
    (by intro h g; rw [evalInd_mul, T.comm])
    ((π.smooth_ind f v).mono fun _ h g => congrArg T (h g))
  map_add' v w := σ.ext_ind f fun g => by simp only [map_add, evalInd_mkInd]
  map_smul' c v := σ.ext_ind f fun g => by
    simp only [map_smul, evalInd_mkInd, RingHom.id_apply]
  comm' _ _ := σ.ext_ind f fun _ => rfl

@[simp] lemma evalInd_ind (T : π.Hom σ) (g : G) (v : π.ind f) :
    σ.evalInd f g (T.ind f v) = T (π.evalInd f g v) := rfl

lemma Hom.ind_mem_compactSub (T : π.Hom σ) {v : π.ind f} (h : v ∈ π.compactSub f) :
    T.ind f v ∈ σ.compactSub f :=
  (mem_compactSub _).mpr (((mem_compactSub _).mp h).mono fun g hg e =>
    hg (by rw [evalInd_ind, e, map_zero]))

def Hom.cind (T : π.Hom σ) : (π.cind f).Hom (σ.cind f) :=
  ((T.ind f).comp (π.cindToInd f)).toCind fun v => T.ind_mem_compactSub f v.property

@[simp] lemma evalCind_cind (T : π.Hom σ) (g : G) (v : π.cind f) :
    σ.evalCind f g (T.cind f v) = T (π.evalCind f g v) := rfl

@[simp] lemma cindToInd_cind (T : π.Hom σ) (v : π.cind f) :
    σ.cindToInd f (T.cind f v) = T.ind f (π.cindToInd f v) := rfl

@[simp] lemma Hom.id_ind (π : SmRep H) :
    (id π).ind f = id (π.ind f) := rfl

lemma Hom.comp_ind {ν : SmRep H} (S : σ.Hom ν) (T : π.Hom σ) :
    (S.comp T).ind f = (S.ind f).comp (T.ind f) := rfl

lemma Hom.injective_ind (T : π.Hom σ) (h : Function.Injective T) :
    Function.Injective (T.ind f) :=
  fun _ _ e => π.ext_ind f fun g => h (congrArg (σ.evalInd f g) e)

def Iso.ind (e : π.Iso σ) : (π.ind f).Iso (σ.ind f) :=
  (e.toHom.ind f).ofInverse (e.symm.toHom.ind f)
    (fun _ => π.ext_ind f fun _ => e.symm_apply_apply _)
    (fun _ => σ.ext_ind f fun _ => e.apply_symm_apply _)

@[simp] lemma evalInd_iso_ind (e : π.Iso σ) (g : G) (v : π.ind f) :
    σ.evalInd f g (e.ind f v) = e (π.evalInd f g v) := rfl

@[simp] lemma Iso.symm_ind (e : π.Iso σ) :
    (e.ind f).symm = e.symm.ind f := rfl

lemma IsIso.ind (h : π.IsIso σ) : (π.ind f).IsIso (σ.ind f) := by
  obtain ⟨e⟩ := h
  exact (e.ind f).isIso

@[simp] lemma Hom.id_cind (π : SmRep H) :
    (id π).cind f = id (π.cind f) := rfl

lemma Hom.comp_cind {ν : SmRep H} (S : σ.Hom ν) (T : π.Hom σ) :
    (S.comp T).cind f = (S.cind f).comp (T.cind f) := rfl

lemma Hom.injective_cind (T : π.Hom σ) (h : Function.Injective T) :
    Function.Injective (T.cind f) :=
  fun _ _ e => π.ext_cind f fun g => h (congrArg (σ.evalCind f g) e)

def Iso.cind (e : π.Iso σ) : (π.cind f).Iso (σ.cind f) :=
  (e.toHom.cind f).ofInverse (e.symm.toHom.cind f)
    (fun _ => π.ext_cind f fun _ => e.symm_apply_apply _)
    (fun _ => σ.ext_cind f fun _ => e.apply_symm_apply _)

@[simp] lemma evalCind_iso_cind (e : π.Iso σ) (g : G) (v : π.cind f) :
    σ.evalCind f g (e.cind f v) = e (π.evalCind f g v) := rfl

@[simp] lemma Iso.symm_cind (e : π.Iso σ) :
    (e.cind f).symm = e.symm.cind f := rfl

lemma IsIso.cind (h : π.IsIso σ) : (π.cind f).IsIso (σ.cind f) := by
  obtain ⟨e⟩ := h
  exact (e.cind f).isIso

variable (π)

lemma evalInd_mul_ne_zero (v : π.ind f) (h : H) (g : G) :
    π.evalInd f (f h * g) v ≠ 0 ↔ π.evalInd f g v ≠ 0 := by
  rw [evalInd_mul, Ne, map_eq_zero_iff _ (π.ρ_bijective h).injective]

lemma locallyConstant_ind (v : π.ind f) :
    IsLocallyConstant (fun g => π.evalInd f g v) := by
  simpa only [Function.comp_def, evalInd_ρ, one_mul] using
    ((π.ind f).locallyConstant_ρ v).comp (π.evalInd f 1)

lemma fixed_ind (v : π.ind f) (S : Set G) :
    v ∈ (π.ind f).fixed S ↔
    ∀ k ∈ S, ∀ g, π.evalInd f (g * k) v = π.evalInd f g v :=
  ⟨fun h k hk g => congrArg (π.evalInd f g) (h k hk),
    fun h k hk => π.ext_ind f (h k hk)⟩

lemma evalCind_mul_ne_zero (v : π.cind f) (h : H) (g : G) :
    π.evalCind f (f h * g) v ≠ 0 ↔ π.evalCind f g v ≠ 0 := by
  rw [evalCind_mul, Ne, map_eq_zero_iff _ (π.ρ_bijective h).injective]

lemma locallyConstant_cind (v : π.cind f) :
    IsLocallyConstant (fun g => π.evalCind f g v) := by
  simpa only [Function.comp_def, evalCind_ρ, one_mul] using
    ((π.cind f).locallyConstant_ρ v).comp (π.evalCind f 1)

lemma fixed_cind (v : π.cind f) (S : Set G) :
    v ∈ (π.cind f).fixed S ↔
    ∀ k ∈ S, ∀ g, π.evalCind f (g * k) v = π.evalCind f g v :=
  ⟨fun h k hk g => congrArg (π.evalCind f g) (h k hk),
    fun h k hk => π.ext_cind f (h k hk)⟩

lemma compact_cind_subset (v : π.cind f) :
    ∃ C ⊆ {g | π.evalCind f g v ≠ 0}, IsCompact C ∧
      ∀ g, π.evalCind f g v ≠ 0 → ∃ h, ∃ x ∈ C, g = f h * x :=
  (boundedMod_cind v).closed
    (((π.locallyConstant_cind f v).isClopen_fiber 0).compl.isClosed)
    (fun h g => (π.evalCind_mul_ne_zero f v h g).mpr)

end OAI.NumberTheory.Langlands.SmRep
