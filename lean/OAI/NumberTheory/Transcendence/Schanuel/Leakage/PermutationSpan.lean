module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.CauchyBound
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Pattern
import Mathlib.Data.Matrix.Composition

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel
namespace Leakage
open Equiv Matrix
open scoped Kronecker

variable {G : Type*} [Monoid G] {Z m : Type} [DecidableEq Z]

/-- Band spanned by permutation matrices. -/
def imageBand (ρ : G →* Perm Z) : Band Z :=
  Submodule.span ℂ (Set.range fun g => (ρ g).pmat ℂ)

namespace imageBand

variable (ρ : G →* Perm Z)

lemma pmat (g : G) : (ρ g).pmat ℂ ∈ imageBand ρ :=
  Submodule.subset_span ⟨g, rfl⟩

lemma one : 1 ∈ imageBand ρ := by simpa using pmat ρ 1

lemma mono {H : Type*} [Monoid H] {ρ : G →* Perm Z} {σ : H →* Perm Z}
    (h : Set.range ρ ⊆ Set.range σ) :
    imageBand ρ ≤ imageBand σ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨t, ht⟩ := h ⟨g, rfl⟩
  exact ⟨t, congrArg (Equiv.pmat ℂ) ht⟩

variable [Fintype Z] {ρ}

lemma mul {a b : Matrix Z Z ℂ}
    (ha : a ∈ imageBand ρ) (hb : b ∈ imageBand ρ) :
    a * b ∈ imageBand ρ := by
  suffices h : imageBand ρ * imageBand ρ ≤ imageBand ρ from
    h (Submodule.mul_mem_mul ha hb)
  rw [imageBand, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
  exact ⟨g*h, by simp only [map_mul, pmat_mul_perm]⟩

lemma commute {a : Matrix Z Z ℂ} (ha : a ∈ imageBand ρ) {e : Perm Z}
    (he : ∀ g, Commute e (ρ g)) :
    Commute (e.pmat ℂ) a := by
  refine (Commute.span_left ?_ a ha).symm
  rintro _ ⟨g, rfl⟩
  rw [commute_iff_eq, ← pmat_mul_perm, ← pmat_mul_perm, (he g).eq]

end imageBand

namespace InBand

variable {ρ : G →* Perm Z}

lemma image_kron (u : Matrix m m ℂ) {a : Matrix Z Z ℂ} (ha : a ∈ imageBand ρ) :
    InBand (imageBand ρ) (u ⊗ₖ a) :=
  fun i j => (imageBand ρ).smul_mem (u i j) ha

lemma image_one [DecidableEq m] (ρ : G →* Perm Z) :
    InBand (imageBand ρ) (1 : Matrix (m × Z) (m × Z) ℂ) := by
  rw [← one_kronecker_one]
  exact image_kron 1 (imageBand.one _)

variable [Fintype Z] [Fintype m] {a b : Matrix (m × Z) (m × Z) ℂ}

lemma image_mul (ha : InBand (imageBand ρ) a) (hb : InBand (imageBand ρ) b) :
    InBand (imageBand ρ) (a * b) := by
  intro i j
  change (compRingEquiv m Z ℂ).symm (a * b) i j ∈ _
  rw [map_mul, Matrix.mul_apply]
  exact Submodule.sum_mem _ fun k _ => imageBand.mul (ha i k) (hb k j)

lemma commute_kron [DecidableEq m] (ha : InBand (imageBand ρ) a) {e : Perm Z}
    (he : ∀ g, Commute e (ρ g)) :
    Commute ((1 : Matrix m m ℂ) ⊗ₖ e.pmat ℂ) a := by
  have aux : (compRingEquiv m Z ℂ).symm ((1 : Matrix m m ℂ) ⊗ₖ e.pmat ℂ) =
      Matrix.scalar m (e.pmat ℂ) := by
    ext i j k l
    by_cases hij : i = j <;> simp [Matrix.scalar, hij]
  rw [commute_iff_eq, ← (compRingEquiv m Z ℂ).symm.injective.eq_iff, map_mul, map_mul,
    aux, ← commute_iff_eq, Matrix.scalar_commute_iff]
  ext i j : 1
  exact imageBand.commute (ha i j) he

end InBand

end Leakage

namespace Pattern

open Presentation Leakage Circuit Equiv
open scoped Alphabet

variable {ι : Type} {w : ThermalScale ι} (P : Pattern w)
variable (X : Type) [Alphabet X]

/-- Lifted permutation on a site-replicated register. -/
def liftPerm (i : ι) : Perm X →* Perm (P.block X i) where
  toFun e := P.embedEquiv e i
  map_one' := rfl
  map_mul' _ _ := rfl

lemma liftPerm_apply (i : ι) (e : Perm X) :
    P.liftPerm X i e = P.embedEquiv e i := rfl

variable {G : Type*} [Monoid G]

/-- Lift a permutation representation. -/
def rep (ψ : G →* Perm X) (i : ι) : G →* Perm (P.block X i) :=
  (P.liftPerm X i).comp ψ

lemma rep_apply (ψ : G →* Perm X) (i : ι) (g : G) :
    P.rep X ψ i g = P.liftPerm X i (ψ g) := rfl

section
variable [CauchyBound] {E : ThermalSystem w} [TightFix E]

lemma ghz_safe_liftPerm (pal : RowMaps E.cold) (X : Type) [Alphabet X] {a b : ℝ} (h : a ≤ b) :
    pal.BandInvariant (fun i => imageBand (P.liftPerm X i)) (P.ghz E X a b) :=
  RowMaps.BandInvariant.of_span pal (P.embedEquiv (X := X) (Y := X))
    (.of_forall fun _ => le_refl _) _ fun e => P.run_embed_ghz E e h

lemma ghz_safe (pal : RowMaps E.cold) (X : Type) [Alphabet X] (ψ : G →* Perm X)
    {a b : ℝ} (h : a ≤ b) :
    pal.BandInvariant (fun i => imageBand (P.rep X ψ i)) (P.ghz E X a b) :=
  (P.ghz_safe_liftPerm pal X h).mono (.of_forall fun _ =>
    imageBand.mono (by rintro _ ⟨g, rfl⟩; exact ⟨ψ g, rfl⟩))

end

variable {X} (M : ThermalReg w)
open scoped Matrix.Norms.L2Operator Kronecker

/-- A relabeling with spectator mode register. -/
def modeEmbed (e : Perm X) : M ◇ P.block X ⇝ M ◇ P.block X :=
  idG ⨷ P.embed e

lemma modeEmbed_mat (e : Perm X) (i : ι) :
    (P.modeEmbed M e).mat i = (1 : Matrix (M i) (M i) ℂ) ⊗ₖ (P.liftPerm X i e).pmat ℂ := rfl

lemma modeEmbed_inv (e : Perm X) : P.modeEmbed M e⁻¹ = invG (P.modeEmbed M e) := rfl

lemma run_modeEmbed {E : ThermalSystem w} (e : Perm X) (x : E M) (y : E (P.block X)) :
    run (P.modeEmbed M e) (x ⊠ y) = x ⊠ run (P.embed e) y := by
  rw [modeEmbed, run_par, run_id]

lemma modeEmbed_bound (e : Perm X) : Bound w (P.modeEmbed M e).mat 0 :=
  ((bound_one w (N := M.idx)).kronecker (bound_pmat w (fun i => P.liftPerm X i e))).mono
    (by simp)

lemma modeEmbed_image (ψ : G →* Perm X) (g : G) (i : ι) :
    InBand (imageBand (P.rep X ψ i)) ((P.modeEmbed M (ψ g)).mat i) :=
  InBand.image_kron 1 (imageBand.pmat (P.rep X ψ i) g)

lemma modeEmbed_commute (ψ : G →* Perm X) (e : Perm X)
    (he : ∀ g, Commute e (ψ g)) (i : ι)
    {a : Matrix ((M ◇ P.block X) i) ((M ◇ P.block X) i) ℂ}
    (ha : InBand (imageBand (P.rep X ψ i)) a) :
    Commute ((P.modeEmbed M e).mat i) a :=
  ha.commute_kron (fun g => (he g).map (P.liftPerm X i))

end Pattern
end OAI.NumberTheory.Transcendence.Schanuel
