module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Planes
public import OAI.NumberTheory.Transcendence.Shared.HeightScale
public import OAI.NumberTheory.Transcendence.Torsion.Summand
import OAI.NumberTheory.Transcendence.Torsion.Lattice
import OAI.NumberTheory.Transcendence.Groups.RationalPoint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The tiny space in Betti coordinates

We characterize the tiny space both by a functorial rationality test
and as the complex form of a summand. `Tight` is the desired stability for
all small-height sequences of forms.
-/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Groups

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]


variable {K : IntermediateField ℚ ℂ} (s : ExpScale ℕ)
variable (P : GL n ℂ) (f : ℕ → n → ℂ)

def zone : Submodule ℂ (n → ℂ) :=
  (flat s f).comap (Matrix.toLin' P.val)

lemma mem_zone (v : n → ℂ) : v ∈ zone s P f ↔ s.Tiny fun i => f i ⬝ᵥ (P.val *ᵥ v) := Iff.rfl

def zoneRat : Submodule ℚ (n → ℚ) :=
  ((zone s P f).restrictScalars ℚ).comap
    (LinearMap.pi fun i => (Algebra.linearMap ℚ ℂ).comp (LinearMap.proj i))

lemma mem_zoneRat (v : n → ℚ) : v ∈ zoneRat s P f ↔ ofRat v ∈ zone s P f := Iff.rfl

/-- Complexification of the rational tiny space. -/
def core : Submodule ℂ (n → ℂ) :=
  Submodule.span ℂ (ofRat '' (zoneRat s P f : Set (n → ℚ)))

lemma core_le : core s P f ≤ zone s P f := by
  rw [core, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact hv

lemma core_rat (v : n → ℚ) : ofRat v ∈ core s P f ↔ v ∈ zoneRat s P f :=
  ⟨fun h => core_le _ _ _ h, fun h => Submodule.subset_span ⟨_, h, rfl⟩⟩

lemma core_summand : ∃ W : Summand n,
    zoneRat s P f = W.over ℚ ∧ core s P f = W.over ℂ := by
  obtain ⟨W, hW⟩ := Summand.exists_over (zoneRat s P f)
  refine ⟨W, hW.symm, ?_⟩
  rw [core, ← hW]
  exact (W.over_eq_span_map (Rat.castHom ℂ)).symm

lemma core_definedOver : DefinedOver ℚ (core s P f : Set (n → ℂ)) := by
  obtain ⟨W, _, hW⟩ := core_summand s P f
  rw [hW]
  exact fun σ _ _ h => W.map_mem_over σ.toRingHom h

lemma core_end (v : n → ℂ) :
    v ∈ core s P f ↔ ∀ l : ℂ →ₗ[ℚ] ℂ, l ∘ v ∈ zone s P f := by
  obtain ⟨W, hW, hC⟩ := core_summand s P f
  rw [hC, W.mem_over]
  refine ⟨fun h l => core_le s P f (by rw [hC]; exact h.map l.toAddMonoidHom), ?_⟩
  intro h
  funext i
  refine sub_eq_zero.mp <| (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun l => ?_
  rw [map_sub, sub_eq_zero]
  have hl : l ∘ v ∈ zoneRat s P f := h ((Algebra.linearMap ℚ ℂ).comp l)
  rw [hW, W.mem_over, Summand.Mem] at hl
  change (l.toAddMonoidHom ∘ mv W.proj v) i = (l ∘ v) i
  rw [mv_intCast_map]
  exact congrFun hl i


lemma core_point (v : n → ℂ) (hv : IsRationalPoint ℚ v) :
    v ∈ core s P f ↔ v ∈ zone s P f := by
  simp only [isRationalPoint_pi_iff, isRationalPoint_iff, Set.mem_range] at hv
  choose u hu using hv
  rw [← show ofRat u = v from funext hu, core_rat, mem_zoneRat]

lemma core_top (h : flat s f = ⊤) : core s P f = ⊤ := by
  ext
  simp [core_end, zone, h]

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
lemma rat_mulVec_comm {A : Matrix m n ℂ} (hA : IsRationalPoint ℚ A)
    (l : ℂ →ₗ[ℚ] ℂ) (v : n → ℂ) :
    l ∘ (A *ᵥ v) = A *ᵥ (l ∘ v) := by
  obtain ⟨B, rfl⟩ := isRationalPoint_matrix_iff_range.mp hA
  ext
  simp only [mulVec, dotProduct, map_apply, Function.comp_apply,
    ← Algebra.smul_def, map_sum, map_smul]

lemma core_pull (Q : GL m ℂ) (g : ℕ → m → ℂ)
    (A : Matrix m n ℂ) (hA : IsRationalPoint ℚ A)
    (h : ∀ v, v ∈ zone s P f ↔ A *ᵥ v ∈ zone s Q g)
    (v) :
    v ∈ core s P f ↔ A *ᵥ v ∈ core s Q g := by
  simp only [core_end, h, rat_mulVec_comm hA]


/-- Stability for all sequences. -/
def Tight (X : Sys K n) : Prop :=
  ∀ (s : ExpScale ℕ) (f : ℕ → n → ℂ), (∀ a, s.OfLight K (fun i => f i a)) →
  ∀ ℓ σ, ∀ v ∈ core s X.P f, (X.rho ℓ σ).val *ᵥ v ∈ core s X.P f

lemma Tight.rigid {X : Sys K n} (h : Tight X) : X.Rigid := by
  constructor
  intro U B ht f hr hh
  let s : ExpScale ℕ := ⟨U, B, ht⟩
  have hf a : s.OfLight K (fun i => f i a) :=
    ⟨fun i => isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp (hr i) a), hh a⟩
  refine ⟨_, core_definedOver s X.P f, h s f hf, fun v hv => ?_⟩
  rw [core_point _ _ _ _ hv, mem_zone]
  exact s.tiny_iff

end OAI.NumberTheory.Transcendence.MumfordTate.D
