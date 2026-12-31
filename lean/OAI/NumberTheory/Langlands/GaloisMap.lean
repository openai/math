module

public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Maps between fields with chosen algebraic closures

We use explicit ring homomorphisms so that e.g. a nonidentity endomorphism
of a field can be used seamlessly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- An embedding of fields plus an extension to our chosen algebraic closures. -/
structure ClosureHom (K L : Type) [Field K] [Field L] where
  base : K →+* L
  bar : AlgClosure K →+* AlgClosure L
  commutes (x : K) : bar (algebraMap K _ x) = algebraMap L _ (base x)

namespace ClosureHom

variable {K L M P : Type} [Field K] [Field L] [Field M] [Field P]

@[ext]
theorem ext {f g : ClosureHom K L} (h : f.bar = g.bar) : f = g := by
  have : f.base = g.base := by
    ext x
    apply (algebraMap L (AlgClosure L)).injective
    rw [← commutes, ← commutes, h]
  cases f
  cases g
  congr

/-- Identity. -/
@[simps base bar]
def id (K : Type) [Field K] : ClosureHom K K where
  base := RingHom.id _
  bar := RingHom.id _
  commutes _ := rfl

/-- Composition. -/
@[simps base bar]
def comp (g : ClosureHom L M) (f : ClosureHom K L) : ClosureHom K M where
  base := g.base.comp f.base
  bar := g.bar.comp f.bar
  commutes x := by simp [commutes]

@[simp] theorem id_comp (f : ClosureHom K L) : (id L).comp f = f := rfl
@[simp] theorem comp_id (f : ClosureHom K L) : f.comp (id K) = f := rfl

theorem comp_assoc (h : ClosureHom M P) (g : ClosureHom L M) (f : ClosureHom K L) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

theorem comp_left_cancel (g : ClosureHom L M) {f f' : ClosureHom K L}
    (h : g.comp f = g.comp f') : f = f' := by
  ext x
  exact g.bar.injective (congrArg (fun r => r.bar x) h)

/-- Galois automorphism as a lift of identity. -/
def auto (σ : AbsGal K) : ClosureHom K K where
  base := RingHom.id _
  bar := σ.toAlgHom.toRingHom
  commutes x := σ.commutes x

@[simp] theorem auto_base (σ : AbsGal K) : (auto σ).base = RingHom.id K := rfl
@[simp] theorem auto_bar_apply (σ : AbsGal K) (x : AlgClosure K) :
    (auto σ).bar x = σ x := rfl

@[simp] theorem auto_one : auto (1 : AbsGal K) = id K := rfl

theorem auto_mul (σ τ : AbsGal K) : auto (σ * τ) = (auto σ).comp (auto τ) := rfl

theorem auto_injective : Function.Injective (auto (K := K)) :=
  fun _ _ h => AlgEquiv.ext (fun x => congrArg (fun r => r.bar x) h)

theorem exists_lift (f : K →+* L) :
    ∃ i : AlgClosure K →+* AlgClosure L,
      ∀ x : K, i (algebraMap K _ x) = algebraMap L _ (f x) := by
  let := ((algebraMap L (AlgClosure L)).comp f).toAlgebra
  let i : AlgClosure K →ₐ[K] AlgClosure L := IsAlgClosed.lift
  exact ⟨i.toRingHom, i.commutes⟩

/-- Choose a lift of a field embedding. -/
def of (f : K →+* L) : ClosureHom K L :=
  ⟨f, (exists_lift f).choose, (exists_lift f).choose_spec⟩

@[simp] theorem of_base (f : K →+* L) : (of f).base = f := rfl

/-- The lifts of an embedding form an `AbsGal K`-torsor. -/
theorem exists_auto (f g : ClosureHom K L) (h : f.base = g.base) :
    ∃ σ : AbsGal K, f.comp (auto σ) = g := by
  let := ((algebraMap L (AlgClosure L)).comp g.base).toAlgebra
  let := f.bar.toAlgebra
  have : IsScalarTower K (AlgClosure K) (AlgClosure L) :=
    .of_algebraMap_eq fun x =>
      calc
        _ = algebraMap L _ (f.base x) := by rw [h]; rfl
        _ = _ := (f.commutes x).symm
  let i : AlgClosure K →ₐ[K] AlgClosure L := ⟨g.bar, g.commutes⟩
  refine ⟨i.restrictNormal' (AlgClosure K), ?_⟩
  ext x
  exact i.restrictNormal_commutes (AlgClosure K) x

private theorem exists_galMap_aux (f : ClosureHom K L) :
    ∃ φ : AbsGal L →* AbsGal K,
      ∀ σ x, f.bar (φ σ x) = σ (f.bar x) := by
  choose φ hφ using fun σ => exists_auto f ((auto σ).comp f) rfl
  have h (σ : AbsGal L) (x : AlgClosure K) :
      f.bar (φ σ x) = σ (f.bar x) :=
    congrArg (fun g => g.bar x) (hφ σ)
  have hmul (σ τ : AbsGal L) : φ (σ * τ) = φ σ * φ τ := by
    ext x
    apply f.bar.injective
    rw [h, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h, h]
  exact ⟨.mk' φ hmul, h⟩

end ClosureHom

open Filter Topology

lemma continuous_gal_of_eventually
    {K L G : Type*} [Field K] [Field L] [Algebra K L]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (φ : G →* Gal(L/K))
    (h : ∀ x, ∀ᶠ σ in 𝓝 (1 : G), φ σ x = x) :
    Continuous φ := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff K L s).mp hs
  let b := Module.finBasis K E
  have hall : ∀ᶠ σ in 𝓝 (1 : G), ∀ i, φ σ (b i) = b i :=
    eventually_all.mpr fun _ => h _
  apply mem_map.mpr
  apply mem_of_superset hall
  intro σ hσ
  apply hsub
  change φ σ ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  let f := E.val.toLinearMap
  have heq : (φ σ).toLinearMap.comp f = f := b.ext hσ
  exact fun x hx => LinearMap.congr_fun heq ⟨x, hx⟩

namespace ClosureHom

variable {K L M : Type} [Field K] [Field L] [Field M]

theorem exists_galMap (f : ClosureHom K L) :
    ∃ φ : AbsGal L →ₜ* AbsGal K,
      ∀ σ x, f.bar (φ σ x) = σ (f.bar x) := by
  obtain ⟨φ, hφ⟩ := exists_galMap_aux f
  refine ⟨⟨φ, continuous_gal_of_eventually φ (fun x => ?_)⟩, hφ⟩
  have h : ∀ᶠ σ in 𝓝 (1 : AbsGal L), σ (f.bar x) = f.bar x :=
    (stabilizer_isOpen_of_isIntegral (K := L) (f.bar x)).mem_nhds
      (Subgroup.one_mem _)
  exact h.mono fun σ hσ => f.bar.injective ((hφ σ x).trans hσ)

/-- Restriction of Galois automorphisms. -/
def galMap (f : ClosureHom K L) : AbsGal L →ₜ* AbsGal K :=
  (exists_galMap f).choose

@[simp] lemma bar_galMap (f : ClosureHom K L) (σ : AbsGal L) (x : AlgClosure K) :
    f.bar (f.galMap σ x) = σ (f.bar x) :=
  (exists_galMap f).choose_spec ..

lemma auto_comp (f : ClosureHom K L) (σ : AbsGal L) :
    (auto σ).comp f = f.comp (auto (f.galMap σ)) := by
  ext x; exact (f.bar_galMap σ x).symm

@[simp] lemma id_galMap_apply (σ : AbsGal K) : (id K).galMap σ = σ :=
  AlgEquiv.ext fun x => (id K).bar_galMap σ x

lemma comp_galMap_apply (g : ClosureHom L M) (f : ClosureHom K L) (σ : AbsGal M) :
    (g.comp f).galMap σ = f.galMap (g.galMap σ) := by
  ext x
  apply (g.comp f).bar.injective
  rw [bar_galMap, comp_bar]
  simp

lemma auto_galMap_apply (σ τ : AbsGal K) :
    (auto σ).galMap τ = σ⁻¹ * τ * σ := by
  ext x
  apply (auto σ).bar.injective
  rw [bar_galMap]
  simp [AlgEquiv.mul_apply]

end ClosureHom

end OAI.NumberTheory.Langlands
