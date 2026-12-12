module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PageMatrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IdealAlignment
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Loop

/-!
# Short witness and accuracy of the rendered double loop

*Arithmetic estimates* H/K. Finite level; for short chains with the stated
accuracy per step, in some markings. The arithmetic information
about a loop is all in the factorization and its change of
labeling to Betti.

`DoubleLoopEstimate` is the archimedean witness with steps available,
`Pinpoint` the final estimate (see also `IdealAlignment.made` for rank,
`IdealAlignment.ready` for full shear form). Proof via `LoopError`.

`L` bounds number of steps (in either direction) in each song.
Accuracy constants may depend on k; no uniformity in k needed here.
-/

@[expose] public section
noncomputable section

-- Moved unchanged from IdealAlignment
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix Equiv

namespace ArithmeticLayout

variable {ι : Type} {I : ι → Type}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

variable {M : Blocks I ℤ} {D : ℕ}
variable [Digit] {K : Region} {X Y C : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  (e : Rack I K X Y C)

/-- Tracks the ideal cumulative permutation in Betti labeling.
`ok step perm` says (matrix) factor is close to permutation. -/
theorem sweepTrail {G : Type*} [Monoid G] (hot rev : Bool) (o : FullOrder (Sigma I))
    {len : Sigma I → ℕ} (s : ∀ j, EvaluationDiagram G (len j)) (hl : ∀ j, len j ≤ D)
    (ok : G → Perm (X × Y) → Prop)
    (up : ∀ j t, ok ((s j).up t) 1)
    (down : ∀ j t, ok ((s j).down t) 1)
    (hit : ∀ j, ok ((s j).hit rev)
      (e.hit hot j.1 rev j.2 ((M j.1).col j.2))) :
    Trail (fun p q g => ok g (q * p⁻¹))
      (tourBound (Sigma I) D) 1 (e.sweep hot (stop rev M)) (tune o s rev) := by
  refine Trail.mono ?_ (tour_le hl)
  rw [← e.sweep_zero (R := ℤ) hot, stop, ← sum_share]
  apply Trail.tuneMove
  intro j a
  rw [sweep_add]
  apply Trail.play (x := fun _ => _) (y := fun _ => _)
  · rw [mul_inv_cancel]
    exact up j
  · rw [mul_inv_cancel]
    exact down j
  · rw [mul_inv_cancel_right,share, ← hit_eq_sweep]
    exact hit j

end ArithmeticLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
open Equiv Matrix ArithmeticLayout
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {I : ι → Type}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [Digit] {K : Region} {X Y C : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  [Finite X] [Finite Y]
  {l d : ℕ}

/-- A witness at the short chain evaluation.

No rank or size hypothesis on M here. See `IdealAlignment M D`. -/
def DoubleLoopEstimate (o : FullOrder (Sigma I)) (e : Rack I K X Y C) (σ : Perm X) (hot : Bool)
    (M : Blocks I ℤ) (L : ℕ) (R : ℝ)
    (U : PageAutomorphism l d X Y) : Prop :=
  ∃ (len : Sigma I → ℕ) (s : ∀ j, EvaluationDiagram (Beat l d X Y) (len j)),
    U = render σ (tune o s) ∧
    (∀ j, len j ≤ L) ∧
    (∀ j rev, (s j).hit rev =
      (thump (e.hit hot j.1 rev j.2 ((M j.1).col j.2))).pmat ℂ) ∧
    (∀ j i, ‖(s j).up i - 1‖ ≤ R * Real.exp (-(d : ℝ))) ∧
    (∀ j i, ‖(s j).down i - 1‖ ≤ R * Real.exp (-(d : ℝ)))

/-- Accuracy to sitewise permutation in each sector.
The last conjuncts are bounds on absolute logs. -/
def Pinpoint {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (p : Bool → Perm (X × Y)) (R : ℝ) (U : PageAutomorphism l d X Y) : Prop :=
  let e := AnnularComparison.pageSector id (Fin d) p l
  let t := R * Real.exp (-(d : ℝ))
  ‖U.val - e.pmat ℂ‖ ≤ t ∧ ‖(U⁻¹).val - (e⁻¹).pmat ℂ‖ ≤ t ∧
  |Real.log ‖U.val‖| ≤ t ∧ |Real.log ‖(U⁻¹).val‖| ≤ t

section flick
omit [Digit]
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- Accuracy to an amplified permutation in a single move. -/
def NearPermutation (R : ℝ) (A : Beat l d X Y) (p : Perm (X × Y)) : Prop :=
  ‖A - (thump p).pmat ℂ‖ ≤ R * Real.exp (-(d : ℝ))

def PermutationAccuracy (R : ℝ) (L : ℕ) (p : Perm (X × Y)) (A : Beat l d X Y) : Prop :=
  Trail (fun x y B => NearPermutation R B (y * x⁻¹)) L 1 p A

variable {R : ℝ} {L : ℕ} {p : Perm (X × Y)} {A : Beat l d X Y}

lemma flick_one (h : ‖A - 1‖ ≤ R * Real.exp (-(d : ℝ))) : NearPermutation R A 1 := by
  rwa [NearPermutation, map_one, pmat_one]

lemma flick_exact (h : A = (thump p).pmat ℂ) (hr : 0 ≤ R) : NearPermutation R A p := by
  rw [NearPermutation, h, sub_self, norm_zero]
  positivity

lemma NearPermutation.back (σ : Perm X) (h : NearPermutation R A p) :
    NearPermutation R (backbeat σ A)
      (MulAut.conj ((σ.prodCongr (.refl Y))⁻¹) p) := by
  rw [NearPermutation, MulAut.conj_apply, map_mul, map_mul, map_inv, map_inv,
    pmat_mul_perm, pmat_mul_perm]
  change ‖backbeat σ A - (margin σ).symm.pmat ℂ * _ * (margin σ).symm.symm.pmat ℂ‖ ≤ _
  rw [← reindex_pmat]
  change ‖backbeat σ A - backbeat σ _‖ ≤ _
  rw [← map_sub, backbeat_apply, l2_opNorm_submatrix_equiv]
  exact h

lemma PermutationAccuracy.back (σ : Perm X) (h : PermutationAccuracy R L p A) :
    PermutationAccuracy R L (MulAut.conj ((σ.prodCongr (.refl Y))⁻¹) p) (backbeat σ A) := by
  let g := MulAut.conj ((σ.prodCongr (.refl Y))⁻¹)
  rw [PermutationAccuracy, ← map_one g]
  refine h.map g (backbeat σ).toMulEquiv.toMonoidHom ?_
  intro x y B hB
  rw [← map_inv, ← map_mul]
  exact hB.back _

lemma PermutationAccuracy.trail (h : PermutationAccuracy R L p A) : Trail (Jet.Click R d) L 1 (thump p) A := by
  refine h.mapVertices thump ?_
  intro x y B hB
  rw [Jet.Click, ← map_inv, ← map_mul]
  exact hB

lemma pageSector_eq_bidir {p : Bool → Perm (X × Y)} (hp : p true = (p false)⁻¹) :
    AnnularComparison.pageSector id (Fin d) p l = Jet.bidir (thump (p false)) := by
  apply Equiv.ext
  rintro ⟨_, (_|_), _⟩
  · rfl
  · rw [AnnularComparison.pageSector, AnnularComparison.sector_apply]
    dsimp only
    rw [hp]
    rfl

end flick

def Precision (L : ℕ) (R S : ℝ) : Prop :=
  ∀ {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {l d : ℕ} {p : Bool → Perm (X × Y)} {a : Bool → Beat l d X Y},
    p true = (p false)⁻¹ →
    (∀ rev, PermutationAccuracy R L (p rev) (a rev)) →
    Pinpoint p S (CompositeHeights.double (a false) (a true))

omit [Digit] in
lemma precision_exists (a : Jet.LoopError) (L : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ S > 0, Precision L R S := by
  obtain ⟨S,hs,w⟩ := a R hr L
  refine ⟨S,hs,?_⟩
  intro X Y _ _ _ _ l d p t hp h
  have v := (h true).trail
  rw [hp, map_inv] at v
  rw [Pinpoint, pageSector_eq_bidir hp]
  exact w (Nat.cast_nonneg d) (h false).trail v

theorem DoubleLoopEstimate.pinpoint {o : FullOrder (Sigma I)} {e : Rack I K X Y C} {σ : Perm X} {hot : Bool}
    {M : Blocks I ℤ} {L : ℕ} {R S : ℝ}
    {U : PageAutomorphism l d X Y} (h : DoubleLoopEstimate o e σ hot M L R U)
    (hr : 0 ≤ R) (pr : Precision (tourBound (Sigma I) L) R S) :
    Pinpoint (fun rev => e.soloist σ hot rev M) S U := by
  obtain ⟨len,s,rfl,hl,hit,up,down⟩ := h
  refine pr (a := fun rev => backbeat σ (tune o s rev)) (e.soloist_inv ..) fun rev => ?_
  have w : PermutationAccuracy R (tourBound (Sigma I) L) (e.sweep hot (stop rev M)) (tune o s rev) :=
    e.sweepTrail hot rev o s hl (NearPermutation R)
      (fun _ _ => flick_one (up ..)) (fun _ _ => flick_one (down ..))
      (fun _ => flick_exact (hit ..) hr)
  exact w.back σ

omit [Fintype ι] in
lemma DoubleLoopEstimate.mono {o : FullOrder (Sigma I)} {e : Rack I K X Y C} {σ : Perm X} {hot : Bool}
    {M : Blocks I ℤ} {L L' : ℕ} {R R' : ℝ}
    {U : PageAutomorphism l d X Y} (h : DoubleLoopEstimate o e σ hot M L R U) (hl : L ≤ L') (hr : R ≤ R') :
    DoubleLoopEstimate o e σ hot M L' R' U := by
  obtain ⟨len,s,rfl,hn,hit,up,down⟩ := h
  have hw := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-(d : ℝ))).le
  exact ⟨len, s, rfl, fun j => (hn j).trans hl, hit, fun _ _ => (up ..).trans hw,
    fun _ _ => (down ..).trans hw⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
