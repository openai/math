module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Continuous H¹ with module-topology coefficients

`ContinuousH1 ρ`: continuous crossed homomorphisms modulo coboundaries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {R S M X Y : Type*}
  [CommRing R] [TopologicalSpace R] [CommRing S] [TopologicalSpace S]
  [AddCommGroup M] [Module R M] [TopologicalSpace X] [TopologicalSpace Y]

variable (R) in
/-- Continuous for the module topology on the target. -/
def MContinuous (f : X → M) : Prop := @Continuous _ _ _ (moduleTopology R M) f

namespace MContinuous
variable {f g : X → M}

lemma iff [TopologicalSpace M] [IsModuleTopology R M] :
    MContinuous R f ↔ Continuous f := by
  rw [eq_moduleTopology R M]
  rfl

lemma comp (hf : MContinuous R f) {u : Y → X} (hu : Continuous u) :
    MContinuous R (fun y => f (u y)) :=
  letI := moduleTopology R M
  Continuous.comp hf hu

lemma const (m : M) : MContinuous R (fun _ : X => m) :=
  letI := moduleTopology R M
  continuous_const

lemma add (hf : MContinuous R f) (hg : MContinuous R g) :
    MContinuous R (fun x => f x + g x) :=
  letI := moduleTopology R M
  haveI := ModuleTopology.continuousAdd R M
  Continuous.add hf hg

lemma smul (hf : MContinuous R f) {r : X → R} (hr : Continuous r) :
    MContinuous R (fun x => r x • f x) :=
  letI := moduleTopology R M
  hr.smul hf

lemma sub (hf : MContinuous R f) (hg : MContinuous R g) :
    MContinuous R (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (continuous_const (y := -1)))

variable {N : Type*} [AddCommGroup N]

lemma mapₛₗ [Module S N] {σ : R →+* S}
    (hf : MContinuous R f) (hσ : Continuous σ) (L : M →ₛₗ[σ] N) :
    MContinuous S (fun x => L (f x)) :=
  letI := moduleTopology R M
  letI := moduleTopology S N
  haveI := ModuleTopology.continuousAdd S N
  (IsModuleTopology.continuous_of_linearMapₛₗ hσ L).comp hf

lemma map [Module R N] (hf : MContinuous R f) (L : M →ₗ[R] N) :
    MContinuous R (fun x => L (f x)) :=
  hf.mapₛₗ continuous_id L

end MContinuous

variable {G : Type*} [Group G] [TopologicalSpace G] (ρ : Representation R G M)

namespace ContinuousH1

/-- Orbit maps are continuous. -/
def ContinuousOrbits : Prop := ∀ x : M, MContinuous R (fun g => ρ g x)

/-- Continuous crossed homomorphisms. -/
def cocycles : Submodule R (G → M) where
  carrier := {d | MContinuous R d ∧ ∀ g h, d (g * h) = d g + ρ g (d h)}
  zero_mem' := ⟨.const _, by simp⟩
  add_mem' {d e} hd he := ⟨hd.1.add he.1, fun g h => by simp [hd.2, he.2, add_add_add_comm]⟩
  smul_mem' c _ hd := ⟨hd.1.smul continuous_const, by simp [hd.2, smul_add]⟩

lemma mem_cocycles {d} :
    d ∈ cocycles ρ ↔ MContinuous R d ∧ ∀ g h, d (g * h) = d g + ρ g (d h) :=
  Iff.rfl

omit [TopologicalSpace R] [TopologicalSpace G] in
/-- Coboundary. -/
def δ : M →ₗ[R] G → M :=
  LinearMap.pi fun g => ρ g - LinearMap.id

omit [TopologicalSpace R] [TopologicalSpace G] in
lemma δ_apply (x g) : δ ρ x g = ρ g x - x := rfl

variable {ρ} in
lemma ContinuousOrbits.δ_mem (h : ContinuousOrbits ρ) (x) : δ ρ x ∈ cocycles ρ := by
  refine ⟨(h x).sub (.const x), ?_⟩
  intro g h
  simp [δ_apply]

/-- Boundaries. -/
def boundaries : Submodule R (cocycles ρ) :=
  (δ ρ).range.comap (cocycles ρ).subtype

end ContinuousH1

open ContinuousH1 in
/--
Continuous H¹ (module topology on coefficients).

Intended under `ContinuousOrbits ρ`: then all coboundaries are continuous.
We don't require orbit continuity to form the type.
-/
abbrev ContinuousH1 := (cocycles ρ) ⧸ boundaries ρ

namespace ContinuousH1

/-- Map from continuous cocycles to cohomology. -/
def mk : cocycles ρ →ₗ[R] ContinuousH1 ρ := (boundaries ρ).mkQ

lemma mk_surjective : Function.Surjective (mk ρ) := (boundaries ρ).mkQ_surjective

variable {ρ} in
lemma mk_eq_zero (d : cocycles ρ) :
    mk ρ d = 0 ↔ ∃ x : M, ∀ g, d.1 g = ρ g x - x := by
  rw [mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact exists_congr fun x => eq_comm.trans funext_iff

variable {ρ} in
lemma mk_eq_mk (d e : cocycles ρ) :
    mk ρ d = mk ρ e ↔ ∃ x : M, ∀ g, d.1 g - e.1 g = ρ g x - x := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero]
  rfl

variable {H N : Type*} [Group H] [TopologicalSpace H] [AddCommGroup N] [Module S N]
  (ρ' : Representation S H N)

/-- Map of actions (allowing group restriction and scalar change). -/
structure ActionMap (σ : R →+* S) where
  φ : H →* G
  L : M →ₛₗ[σ] N
  continuous_φ : Continuous φ
  continuous_σ : Continuous σ
  comm : ∀ h x, L (ρ (φ h) x) = ρ' h (L x)

namespace ActionMap

variable {ρ ρ'} {σ : R →+* S} (f : ActionMap ρ ρ' σ)

/-- Map on cocycles. -/
def Z : cocycles ρ →ₛₗ[σ] cocycles ρ' where
  toFun d := ⟨fun h => f.L (d.1 (f.φ h)), by
    refine ⟨(d.2.1.comp f.continuous_φ).mapₛₗ f.continuous_σ f.L, fun g h => ?_⟩
    simp [d.2.2, f.comm]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f.L _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => f.L.map_smulₛₗ _ _)

lemma Z_apply (d h) : (f.Z d).1 h = f.L (d.1 (f.φ h)) := rfl

/-- Map on cohomology. -/
def map : ContinuousH1 ρ →ₛₗ[σ] ContinuousH1 ρ' :=
  (boundaries ρ).mapQ (boundaries ρ') f.Z (by
    rintro d ⟨x, hx : δ ρ x = d.1⟩
    refine ⟨f.L x, show δ ρ' (f.L x) = (f.Z d).1 from funext fun h => ?_⟩
    rw [Z_apply, ← hx, δ_apply, δ_apply, map_sub, f.comm])

lemma map_mk (d) : f.map (ContinuousH1.mk ρ d) = ContinuousH1.mk ρ' (f.Z d) := rfl

lemma leftInverse {τ : S →+* R} (g : ActionMap ρ' ρ τ)
    (h : Function.LeftInverse f.φ g.φ) (k : Function.LeftInverse g.L f.L) :
    Function.LeftInverse g.map f.map := by
  rintro x
  obtain ⟨d, rfl⟩ := mk_surjective ρ x
  rw [map_mk, map_mk]
  congr 1
  exact Subtype.ext (funext fun a => by rw [Z_apply, Z_apply, h _, k _])

end ActionMap
end ContinuousH1
end OAI.NumberTheory.Transcendence
