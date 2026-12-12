module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Probe
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Arc
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.RowStatistics

/-!
# Reading a statistic

Wrappers around D.Readout for the ThermalInput setup (archimedean page temperatures).
Two amplitudes allowed, in arena temperature units.
Credits that development and manuscripts; especially MetricCompletion (cf. meter in
MetricCompletion.Registry on the amplified space). Also Arc, Tail for steps; chord
proof here adapted from Arc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet unitInterval

namespace ThermalInput
lemma k_mul_nonneg (F : ThermalInput) {x : ℝ} (h : 0 ≤ x) : 0 ≤ F.k * x :=
  mul_nonneg F.k_pos.le h

lemma sites_v (F : ThermalInput) (n : ℕ) : (F.sites n).v = 2 ^ n := rfl

variable [OperatorBounds] [NegligiblePermutation] [Digit] (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ)

abbrev flashSkein := Hall.skein F.C F.allows_digit

variable {X Y Z L H : Type} [Alphabet X] {u v : ℝ}

def flashStat (f : X → Y) (u v : ℝ) : Hall F.C (F.page n X) :=
  (F.flashSkein.read (F.sites n) f 0 (F.k * u) (F.k * v)).val

lemma flashStat_diagonal (f : X → Y) (hv : 0 ≤ v) :
    F.flashStat n f v v = F.C.ghz (F.page n X) 0 (F.k * v) := by
  rw [flashStat, F.flashSkein.read_diag _ _ (F.k_mul_nonneg hv)]
  rfl

lemma flashStat_zero (f : X → Y) :
    F.flashStat n f 0 0 = hallO F.C (F.page n X) := by
  rw [F.flashStat_diagonal n _ le_rfl, mul_zero, F.C.jarLeague.ghz_zero]

lemma flashStat_pair [Alphabet L] (f : X → Y) (g : L → H)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    F.flashStat n (Prod.map f g) u v =
      run ((F.sites n).zip X L)
        (F.flashStat n f u v ⊠ F.flashStat n g u v) :=
  congrArg CoreState.val (F.flashSkein.read_pair _ _ _ (F.k_mul_nonneg hu) (F.k_mono hv))

lemma run_flashStat [Alphabet L] (e : X ≃ L) (f : X → Y) (hu : 0 ≤ u) (hv : u ≤ v) :
    run ((F.sites n).embed e) (F.flashStat n f u v) =
      F.flashStat n (f ∘ e.symm) u v :=
  congrArg CoreState.val (F.flashSkein.run_read _ _ _ (F.k_mul_nonneg hu) (F.k_mono hv))

lemma flashStat_const (y : Y) (hu : 0 ≤ u) (hv : u ≤ v) :
    F.flashStat n (fun _ : X => y) u v = F.C.ghz (F.page n X) 0 (F.k * u) :=
  congrArg CoreState.val (F.flashSkein.read_const _ _ y (F.k_mul_nonneg hu) (F.k_mono hv))

lemma flashStat_id (hu : 0 ≤ u) (hv : u ≤ v) :
    F.flashStat n (@id X) u v = F.C.ghz (F.page n X) 0 (F.k * v) :=
  congrArg CoreState.val (F.flashSkein.read_id _ _ (F.k_mul_nonneg hu) (F.k_mono hv))

lemma flashStat_eq {f : X → Y} {g : X → Z} (h : Refines f g) (k : Refines g f)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    F.flashStat n f u v = F.flashStat n g u v :=
  congrArg CoreState.val (F.flashSkein.read_eq _ h k (F.k_mul_nonneg hu) (F.k_mono hv))

lemma flashStat_invariant (f : X → Y) (e : ∀ i, Equiv.Perm (F.page n X i))
    (he : ∀ i (x y : F.page n X i),
      (∀ j, f (x j) = f (y j)) → ∀ j, f (e i x j) = f (e i y j))
    (hu : 0 ≤ u) (hv : u ≤ v) :
    run (AdmissibleGate.perm e) (F.flashStat n f u v) = F.flashStat n f u v :=
  congrArg CoreState.val (F.flashSkein.invariant (F.sites n) f e he (F.k_mul_nonneg hu) (F.k_mono hv))

/-- Direct realization of any balanced reading from its factorization.
Such factorizations exist by `Bins.Fair.split`. -/
lemma stepRead_flash [Alphabet L] [Alphabet H] (e : X ≃ L × H)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    F.stepRead n e u v = F.flashStat n (fun x => (e x).2) u v := by
  have h := F.flashSkein.read_snd (F.sites n) L H (F.k_mul_nonneg hu) (F.k_mono hv)
  change _ = F.flashStat n (Prod.snd ∘ e.symm.symm) u v
  rw [← F.run_flashStat _ _ _ hu hv, flashStat, h]
  rfl

variable {u' v' : ℝ}

lemma flashStat_sq_long {f : X → Y} {g : X → Z} (h : Refines f g)
    (hu : 0 ≤ u) (hv : u ≤ v) (hu' : 0 ≤ u') (hv' : u' ≤ v') :
    dist (F.flashStat n f u v) (F.flashStat n g u' v') ^ 2 =
      F.unit n ^ 2 * ((v - v') ^ 2 * shannon g +
        (v - u') ^ 2 * (shannon f - shannon g) +
        (u - u') ^ 2 * (width X - shannon f)) := by
  rw [flashStat, flashStat, CoreState.dist_val, F.flashSkein.dist_read_read_sq _ h
    (F.k_mul_nonneg hu) (F.k_mono hv) (F.k_mul_nonneg hu') (F.k_mono hv'),
    sites_v, unit_sq]
  ring

lemma flashStat_sq {f : X → Y} {g : X → Z} (h : Refines f g)
    (hu : 0 ≤ u) (hv : u ≤ v) :
    dist (F.flashStat n f u v) (F.flashStat n g u v) ^ 2 =
      F.unit n ^ 2 * (v - u) ^ 2 * (shannon f - shannon g) := by
  rw [flashStat_sq_long _ _ h hu hv hu hv]
  ring

lemma flashStat_chord (f : X → Y)
    (hu : 0 ≤ u) (hv : u ≤ v) (hu' : 0 ≤ u') (hv' : u' ≤ v') (t : I) :
    chord (F.flashStat n f u v) (F.flashStat n f u' v') t =
      F.flashStat n f ((1 - t) * u + t * u') ((1 - t) * v + t * v') := by
  have a := unitInterval.nonneg t
  have b := unitInterval.one_minus_nonneg t
  have p := add_nonneg (mul_nonneg b hu) (mul_nonneg a hu')
  have q := add_le_add (mul_le_mul_of_nonneg_left hv b) (mul_le_mul_of_nonneg_left hv' a)
  have r := Refines.refl f
  symm
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg a dist_nonneg)
    rw [flashStat_sq_long _ _ r p q hu hv, mul_pow, flashStat_sq_long _ _ r hu hv hu' hv']
    apply le_of_eq; ring
  · apply le_of_sq_le_sq _ (mul_nonneg b dist_nonneg)
    rw [flashStat_sq_long _ _ r p q hu' hv', mul_pow, flashStat_sq_long _ _ r hu hv hu' hv']
    apply le_of_eq; ring

lemma flashStat_shorten (f : X → Y) (hu : 0 ≤ u) (hv : u ≤ v) (t : I) :
    chord (hallO _ _) (F.flashStat n f u v) t = F.flashStat n f (t * u) (t * v) := by
  simpa only [flashStat_zero, mul_zero, zero_add] using
    F.flashStat_chord n f le_rfl le_rfl hu hv t

lemma balanced_flashStat (f : X → Y) (u v : ℝ) :
    Balanced (hallO _ _) (F.flashStat n f u v) :=
  (F.flashSkein.read (F.sites n) f 0 (F.k * u) (F.k * v)).balanced

end ThermalInput

lemma ThermalInput.uSig_sq (F : ThermalInput) (hk : 1 ≤ F.k) (n : ℕ) (T : ℝ) :
    uSig F.k n T ^ 2 = F.unit n ^ 2 * T ^ 2 * Real.log F.k := by
  rw [uSig, mul_pow, uMac_sq hk, F.unit_sq]
  ring

namespace HodgeBounds.AnnularComparison

def cost [Digit] {X Y Z : Type} [Alphabet X] (f : X → Y) (g : X → Z) : ℝ :=
  (unif X).CE f g + (unif X).CE g f

/-- Lemma H.4. -/
class TangentEntropy : Prop extends OperatorBounds, NegligiblePermutation where
  lower [Digit] {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]
    (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ) {f : X → Y} {g : X → Z} {T : ℝ}
    (hf : Bins.Fair f) (hg : Bins.Fair g) (hk : 1 < F.k) (hT : 0 < T) :
    cost f g / Real.log F.k ≤
      (tangent (hallO F.C (F.page n X))
        (F.flashStat n f 0 T) (F.flashStat n g 0 T) / uSig F.k n T) ^ 2

end HodgeBounds.AnnularComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
