module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomEtView
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSpace
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.LandsIn
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Étale spaces for Abel–Jacobi

Choice of model of absolute Galois group via an archimedean embedding.
Geometric adic cohomology and action with Tate twist.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Cell Arith.Local

variable {k : Type} [Field k] [NumberField k]
  (s : k →+* ℂ)

def fieldOf : IntermediateField ℚ ℂ :=
  s.toRatAlgHom.fieldRange

instance : NumberField (fieldOf s) :=
  NumberField.of_ringEquiv _ _ s.toRatAlgHom.equivFieldRange.toRingEquiv

lemma lands : LandsIn s (fieldOf s) :=
  fun x => ⟨x, rfl⟩

lemma landsQ : LandsIn s qbar := (lands s).qbar_of_nf

abbrev emb := (landsQ s).lift

/-- Absolute Galois group, via qbar. -/
abbrev Γ := GK (fieldOf s)

lemma mem_Γ {g : GQ} : g ∈ Γ s ↔ ∀ x, g (emb s x) = emb s x := by
  rw [Γ, mem_GK]
  refine ⟨fun h x => h _ (lands s x), fun h y hy => ?_⟩
  obtain ⟨x,hx⟩ := hy
  rw [← show emb s x = y from Subtype.ext hx, h]

lemma Γ_apply (g : Γ s) (x) : g.val (emb s x) = emb s x :=
  (mem_Γ s).mp g.prop x

lemma algebraic :
    letI := (emb s).toAlgebra
    Algebra.IsAlgebraic k qbar :=
  letI := (emb s).toAlgebra
  Algebra.IsAlgebraic.tower_top (K := ℚ) _

lemma algClosure :
    letI := (emb s).toAlgebra
    IsAlgClosure k qbar :=
  letI := (emb s).toAlgebra
  ⟨inferInstance, algebraic s⟩

/-- Identification as topological groups. -/
def gammaGal :
    letI := (emb s).toAlgebra
    Γ s ≃ₜ* Gal(qbar/k) :=
  letI := (emb s).toAlgebra
  letI : Algebra.IsAlgebraic k qbar := algebraic s
  { toFun := fun g => { g.val with commutes' := Γ_apply s g }
    invFun := fun g => ⟨g.restrictScalars ℚ, (mem_Γ s).mpr g.commutes⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := continuous_krull_iff.mpr fun x _ g =>
      continuous_krull_iff.mp continuous_subtype_val x
        (Algebra.IsAlgebraic.isAlgebraic x) g
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact continuous_krull_iff.mpr fun x _ g =>
        eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g }

lemma gammaGal_apply (g x) :
    letI := (emb s).toAlgebra
    gammaGal s g x = g.val x := rfl

def Over (t : k →+* ℂ) (σ : GQ) : Prop := ∀ x, σ (emb s x) = emb t x

lemma exists_over (t : k →+* ℂ) : ∃ σ, Over s t σ :=
  letI := (emb s).toAlgebra
  ⟨AlgEquiv.ofBijective ((emb t).toRatAlgHom.liftNormal qbar)
    (AlgHom.normal_bijective ℚ qbar qbar _),
    (emb t).toRatAlgHom.liftNormal_commutes qbar⟩

variable {s} {t u : k →+* ℂ} {σ τ : GQ}

lemma Over.one : Over s s 1 := fun _ => rfl

lemma Over.mul (h : Over s t σ) (h' : Over u s τ) : Over u t (σ * τ) :=
  fun x => (congrArg σ (h' x)).trans (h x)

lemma Over.inv (h : Over s t σ) : Over t s σ⁻¹ := by
  intro x; rw [← h x]; exact σ.symm_apply_apply _

lemma Over.of (g : Γ s) : Over s s g := Γ_apply s g

/-- Transport back to the first Galois group by conjugation. -/
def Over.back (h : Over s t σ) : Γ t →* Γ s where
  toFun g := ⟨σ⁻¹ * g * σ, (mem_Γ s).mpr ((h.inv.mul (.of g)).mul h)⟩
  map_one' := Subtype.ext (by change σ⁻¹ * 1 * σ = 1; simp)
  map_mul' g r := Subtype.ext (by dsimp; group)

lemma Over.backComm (h : Over s t σ) (g) : σ * h.back g = g * σ := by
  change σ * (σ⁻¹ * g * σ) = _
  group

lemma Over.continuous_back (h : Over s t σ) : Continuous (h.back) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

variable (X : Cell (SchFT k)) (a : ℕ) (p : Nat.Primes) (i : ℤ)

/-- Tate-twisted transport, identifying Tate with ℤ_p via the usual
roots of unity. -/
def etTransport (h : Over s t σ) :
    X.geomETZ (emb s) p i →ₗ[ℤ_[p]] X.geomETZ (emb t) p i :=
  (cycQ p σ).val ^ a • X.geomETZconj σ h p i

lemma etTransport_one :
    etTransport X a p i (s := s) .one = LinearMap.id := by
  simp [etTransport, geomETZconj_one]

lemma etTransport_mul (h : Over s t σ) (h' : Over u s τ) :
    etTransport X a p i (h.mul h') =
      etTransport X a p i h ∘ₗ etTransport X a p i h' := by
  refine LinearMap.ext fun x => ?_
  simp [etTransport, X.geomETZconj_mul p i σ h τ h', mul_pow, mul_smul]

variable (s) in
/-- Étale space for Abel–Jacobi. -/
def geometricEt : EtSpace (Γ s) p where
  M := X.geomETZ (emb s) p i
  ρ := {
    toFun := fun g => etTransport X a p i (.of g)
    map_one' := etTransport_one X a p i
    map_mul' := fun g g' => etTransport_mul X a p i (.of g) (.of g') }

lemma geometricEt_ρ (g : Γ s) :
    (geometricEt s X a p i).ρ g = etTransport X a p i (.of g) := rfl

attribute [local implicit_reducible] geometricEt

lemma etTransport_back (h : Over s t σ) (g : Γ t) (x) :
    etTransport X a p i h ((geometricEt s X a p i).ρ (h.back g) x) =
      (geometricEt t X a p i).ρ g (etTransport X a p i h x) := by
  rw [geometricEt_ρ, geometricEt_ρ, ← LinearMap.comp_apply, ← etTransport_mul,
    ← LinearMap.comp_apply, ← etTransport_mul]
  congr 2
  exact h.backComm g

variable {X} {Y : Cell (SchFT k)}

lemma etTransport_pull (f : X ⟶ Y) (h : Over s t σ) (x) :
    etTransport X a p i h (geomETZpull (emb s) p i f x) =
      geomETZpull (emb t) p i f (etTransport Y a p i h x) := by
  simp only [etTransport, LinearMap.smul_apply, map_smul]
  exact congrArg ((cycQ p σ).val ^ a • ·) (geomETZpull_conj p i σ h f x).symm

variable {i} in
lemma etTransport_δ (f : X ⟶ Y) {j} (e : i+1=j) (h : Over s t σ) (x) :
    etTransport (cone f) a p j h (geomETZδ (emb s) p f e x) =
      geomETZδ (emb t) p f e (etTransport X a p i h x) := by
  simp only [etTransport, LinearMap.smul_apply, map_smul]
  exact congrArg ((cycQ p σ).val ^ a • ·) (geomETZδ_conj p σ h f e x).symm

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
