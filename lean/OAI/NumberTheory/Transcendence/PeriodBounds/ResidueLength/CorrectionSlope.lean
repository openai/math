module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Recentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicPaths
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.RowStatistics
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Correction slope before stabilization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Needle

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet NNReal

-- copied (to avoid importing another ancient model for one private-used lemma).
lemma slope {Z : Type*} [MetricSpace Z] [Space Z] (p q : Ray Z)
    (C d : ℝ) (h : ∀ t : ℝ≥0, dist (p t) (q t) ≤ C + 2*t*d)
    (t : ℝ≥0) : dist (p t) (q t) ≤ dist (p 0) (q 0) + 2*t*d := by
  let f (s : ℝ≥0) := dist (p s) (q s) - 2*s*d
  have H (s) : f s ≤ ⨆ s, f s :=
    le_ciSup (f := f) ⟨C, by rintro _ ⟨s, rfl⟩; exact sub_le_iff_le_add.mpr (h s)⟩ s
  have M (r : Ray Z) (s : ℝ≥0) : r s = chord (r 0) (r (s+s)) halfTime := by
    apply eq_chord <;>
      rw [Ray.dist_eq, Ray.dist_zero] <;>
      simp [NNReal.dist_eq] <;> linarith
  have step : (⨆ s, f s) ≤ dist (p 0) (q 0) / 2 + (⨆ s, f s) / 2 := by
    apply ciSup_le
    intro s
    have h₁ := dist_chord_le (p 0) (p (s+s)) (q 0) (q (s+s)) halfTime
    rw [← M, ← M, coe_halfTime] at h₁
    have h₂ := H (s+s)
    dsimp [f] at h₂ ⊢
    linarith
  exact sub_le_iff_le_add.mp ((H t).trans (by linarith))

variable {ι : Type} {m : ValuedScale ι}

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def corr (f : X ≃ Y) : Equiv.Perm (Y × Y) :=
  byKey (fun u =>
    (((f.symm.trans (Equiv.addLeft (f.symm u))).trans f).trans (Equiv.subRight u)))

lemma corr_ff (f : X ≃ Y) (x p : X) :
    corr f (f x, f p) = (f x, f (x+p)-f x) := by
  simp [corr]

def fee {Y : Type} [AddCommGroup Y] (e : Equiv.Perm (Y × Y)) : ℝ :=
  √(width ↥(Set.range fun p => (e p).2 - p.2))

lemma fee_corr (f : X ≃ Y) : fee (corr f) = RecenteringSystem.error f := by
  have h := (f.prodCongr f).surjective.range_comp
    (fun p => (corr f p).2 - p.2)
  unfold fee RecenteringSystem.error
  rw [← h]
  simp [Function.comp_def, Prod.map, corr_ff]

end

variable [Digit] (P : Sites m)

section
variable {X Y : Type} [Alphabet X] [AddCommGroup X] [Alphabet Y] [AddCommGroup Y]

/-- The X+P gate with swap at the end. -/
def g (X : Type) [Alphabet X] [AddCommGroup X] :
    P.row X ◇ P.row X ⇝ P.row X ◇ P.row X :=
  Crossing.change (fun i => @Equiv.addLeft (Fin (P.length i) → X) _) ⨟ swapG

def act (e : Equiv.Perm (Y × Y)) :
    P.row Y ◇ P.row Y ⇝ P.row Y ◇ P.row Y :=
  P.zip Y Y ⨟ P.embed e ⨟ invG (P.zip Y Y)

lemma switch (f : X ≃ Y) :
    g P X ⨟ P.embed f ⨷ P.embed f =
      (P.embed f ⨷ P.embed f) ⨟ act P (corr f) ⨟ g P Y := by
  hatch!
  rintro i ⟨x,p⟩
  apply Prod.ext
  · funext j
    change f (x j + p j) =
      (corr f (f (x j), f (p j))).1 + (corr f (f (x j), f (p j))).2
    simp [corr_ff]
  · rfl

end

variable {W : Safe m → Type 1} [Wires W] [∀ X, MetricSpace (W X)]
  [IsometricGates W] [Nice W] (R : TemperatureCalibration W)

def stick (Y : Type) [Alphabet Y] : Ray (W (P.row Y)) where
  path s := R.heat _ 0 s
  speed := √((P.row Y).rate / 2)
  dist_eq s t := by
    have h := P.neat_row Y
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [R.dist_heat h s.coe_nonneg t.coe_nonneg, mul_pow,
      Real.sq_sqrt (by have := h.hasRate.nonneg; positivity)]
    simp [NNReal.dist_eq, mul_comm]

variable [∀ X, Space (W X)] {X Y : Type} [Alphabet Y] [AddCommGroup Y]

theorem early (e : Equiv.Perm (Y × Y)) (a b : W (P.row Y)) (t : ℝ≥0) :
    dist (run (act P e) (a ⊠ R.heat (P.row Y) 0 t)) (b ⊠ R.heat _ 0 t) ≤
      dist (run (act P e) (a ⊠ R.heat (P.row Y) 0 0)) (b ⊠ R.heat _ 0 0) +
        2*t*(√(P.v / 2) * fee e) := by
  let o := R.heat (P.row Y) 0 0
  refine slope (((RecenteringSystem.idle a).pack (stick P R Y)).map (isometry_run _))
    ((RecenteringSystem.idle b).pack (stick P R Y)) (dist a o + dist o b) (√(P.v / 2) * fee e) ?_ t
  intro s
  let w := R.heat (P.row Y) 0 s
  have h : dist (run (act P e) (o ⊠ w)) (o ⊠ w) ≤ 2*s*(√(P.v / 2) * fee e) := by
    rw [dist_comm, fee]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow (√_), Real.sq_sqrt (by have := P.v_nonneg; positivity),
      Real.sq_sqrt (width_nonneg _), ← dist_run (P.zip Y Y), act, run_seq, run_seq, run_inv']
    exact (R.dist_run_split_sq_le P e le_rfl s.coe_nonneg).trans_eq (by ring)
  change dist (run (act P e) (a ⊠ w)) (b ⊠ w) ≤ _
  refine (dist_triangle4 _ (run (act P e) (o ⊠ w)) (o ⊠ w) _).trans ?_
  rw [dist_run, dist_pack_right, dist_pack_right]
  linarith

variable [Alphabet X] [AddCommGroup X]

theorem cost (f : X ≃ Y) (a : W (P.row X)) (b : W (P.row Y))
    (t : ℝ) (ht : 0 ≤ t) :
    let d (s : ℝ) :=
      dist (run (P.embed f ⨷ P.embed f) (run (g P X) (a ⊠ R.heat (P.row X) 0 s)))
        (run (g P Y) (b ⊠ R.heat (P.row Y) 0 s))
    d t ≤ d 0 + 2*t*(√(P.v / 2) * RecenteringSystem.error f) := by
  dsimp only
  rw [← run_seq (g P X), ← run_seq (g P X), switch,
    run_seq, run_seq, run_par, dist_run, run_seq, run_seq, run_par, dist_run,
    R.run_heat (P.neat_row X) _ ht, R.run_heat (P.neat_row X) _ le_rfl, ← fee_corr]
  exact early P R _ _ _ ⟨t,ht⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Needle
