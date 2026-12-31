module

public import OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Series
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Formula
public import OAI.NumberTheory.Langlands.AG.ChowSegre
public import OAI.NumberTheory.Langlands.AG.Wide
public import OAI.NumberTheory.Langlands.AG.BivReal

/-!
# Volume formula in bivariant Chow theory

Use quotient convention throughout: E is the **dual** tangent bundle.
Pass any real degree functional on operations (e.g., pairing with a fixed
proper cycle).
-/

@[expose] public section
noncomputable section
open CategoryTheory PowerSeries

namespace OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
open AG Vol

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {X : Space k} {ι : Type} {n : ι → ℕ} (E : ι → QC X)

def p (i : ι) : RA (DirSpace E) := RA.of (c1 (O1 E i))

def s (i : ι) : PowerSeries (RA X) :=
  (segreDual (E i)).map RA.of.toRingHom

variable [Fintype ι]

/-- Integral over the weighted simplex (`vol:integral`, without the external
density factor). -/
def volume (n : ι → ℕ) (d : ℕ) (deg : RA X →ₗ[ℝ] ℝ)
    (H : RA X) (w : ι → ℝ) (j : ℝ) : ℝ :=
  contact (dirDim n d) (deg ∘ₗ RA.integral (flatOp (π E)))
    (RA.pull (π E) H) (p E) w j

variable {E}

lemma bproper [GrassChowAPI k] (h : ∀ i, (E i).IsBundle) :
    BProper (π E) :=
  BProper.wide (fun i => grass_proper (h i) _)

variable [FlatBasic k]

lemma bsmooth [GrassChowAPI k] (h : ∀ i, (E i).HasRank (n i)) :
    BSmooth (π E) (∑ i, (n i - 1)) :=
  BSmooth.wide (fun i => by simpa using grass_smooth (h i) 1)

variable [ProjChowAPI k] [ChernAPI k] (h : ∀ i, (E i).HasRank (n i))
include h

lemma integral_pow (b : ι → ℕ) :
    RA.integral (flatOp (π E)) (∏ i, (p E i) ^ b i) =
      ∏ i, RA.of ((flatOp (Grass.π (E i) 1)).integral (hyperplane (E i) ^ b i)) := by
  have e (i : ι) : (p E i)^b i =
      RA.of (A.pull (proj E i) (hyperplane (E i) ^ b i)) := by
    rw [map_pow, map_pow, p, O1, c1_pull]
    rfl
  simp_rw [e]
  rw [π, ← map_prod, RA.integral_of,
    flatOp_wide (fun i => (grass_smooth (h i) 1).flat),
    Op.integral_wide _ (fun i => grass_proper (h i).isBundle _), map_prod]

lemma integral_small (b : ι → ℕ) (hb : ∃ i, b i < n i - 1) :
    RA.integral (flatOp (π E)) (∏ i, (p E i) ^ b i) = 0 := by
  obtain ⟨i, hb⟩ := hb
  rw [integral_pow h]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [integral_hyperplane_small (h i) hb, map_zero]

variable (hn : ∀ i, 0 < n i)
include hn

lemma integral_push (a : ι → ℕ) :
    RA.integral (flatOp (π E)) (∏ i, (p E i) ^ (n i-1+a i)) =
      ∏ i, coeff (a i) (s E i) := by
  rw [integral_pow h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_hyperplane (h i) (hn i), s, coeff_map]
  rfl

variable (d : ℕ) (deg : RA X →ₗ[ℝ] ℝ) (H : RA X) {w : ι → ℝ} {j : ℝ}

theorem volume_eq_expansion [DecidableEq ι] (hw : ∀ i, 0 < w i) (hj : 0 ≤ j) :
    volume E n d deg H w j =
      expansion n d w (fun r a => deg (dp r H * ∏ i, coeff (a i) (s E i))) j := by
  have pr := bproper (fun i => (h i).isBundle)
  refine contact_eq_expansion n d _ _ _ _ ?_ ?_ hn hw hj
  · intro t b _ hb
    rw [LinearMap.comp_apply, ← map_dp, RA.integral_pull_mul _ pr, integral_small h b hb,
        mul_zero, map_zero]
  · intro t a _
    rw [LinearMap.comp_apply, ← map_dp, RA.integral_pull_mul _ pr, integral_push h hn]

theorem volume_eq_seriesCap (hw : ∀ i, 0 < w i) (hj : 0 ≤ j) :
    volume E n d deg H w j =
      deg (seriesCap (∑ i, n i) d H (widthSeries n w (s E)) j) := by
  classical
  rw [seriesCap_eq_expansion, map_expansion, volume_eq_expansion h hn d deg H hw hj]

end OAI.NumberTheory.Langlands.LatticeModifications.DirSpace
