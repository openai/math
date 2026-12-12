module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Frame
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Step
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterTemperatures

/-!
# External readings

Metric geometry of step readings for *Arithmetic estimates*, as used in
the rectangle setup and applications.
Credits: that paper, project. Directly uses PeriodBounds.FlagTests.TemplateLaws; also
PeriodBounds.MetricCompletion.RegisterTemperatures on pages (distance calculation here like dist_flask_sq,
specialized to the two-factor step).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

namespace HodgeBounds.AnnularComparison.Rect

variable {ι : Type} {m : ValuedScale ι} {E : Safe m}
    {X : Safe m → Type*} [Wires X] [∀ A, MetricSpace (X A)]
    {Y : Safe m → Type*} [Wires Y] [∀ A, MetricSpace (Y A)]

lemma balanced_map {x y : X E} (h : Balanced x y)
    {f : X E → Y E} {g : X (E ◇ E) → Y (E ◇ E)}
    (hf : Isometry f) (hg : Isometry g) (hp : ∀ a b, g (a ⊠ b) = f a ⊠ f b) :
    Balanced (f x) (f y) := by
  unfold OAI.NumberTheory.Transcendence.Schanuel.Circuit.Balanced
  rw [← hp, ← hp, hf.dist_eq, hg.dist_eq]
  exact h

lemma Straight.map {x : ℝ → X E} (h : Straight x)
    {f : X E → Y E} {g : X (E ◇ E) → Y (E ◇ E)}
    (hf : Isometry f) (hg : Isometry g) (hp : ∀ a b, g (a ⊠ b) = f a ⊠ f b) :
    Straight (fun t => f (x t)) where
  dist_eq ht ht' := by simp only [hf.dist_eq]; exact h.dist_eq ht ht'
  balanced ht ht' := balanced_map (h.balanced ht ht') hf hg hp

end HodgeBounds.AnnularComparison.Rect

namespace ThermalInput

variable [OperatorBounds] (F : ThermalInput) [Fact (FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ) {X L H : Type} [Finite X] [Nonempty X] [Finite L] [Nonempty L]
  [Finite H] [Nonempty H] (e : X ≃ L × H)
  {u v u' v' : ℝ}

lemma stepRead_diag (u : ℝ) :
    F.stepRead n e u u = F.C.ghz (F.page n X) 0 (F.k * u) := by
  have h := F.C.jarLeague
  rw [stepRead, h.pack_ghz (F.warm_page n L) (F.warm_page n H)]
  exact (congrArg (run _) (h.run_ghz _
    ((F.warm_page n L).pair (F.warm_page n H)) _ _)).trans
    (h.run_ghz _ (F.warm_page n (L × H)) _ _)

lemma stepRead_zero : F.stepRead n e 0 0 = hallO F.C (F.page n X) := by
  rw [stepRead_diag, mul_zero, F.C.jarLeague.ghz_zero]

lemma stepRead_balanced (u v u' v' : ℝ) :
    Balanced (F.stepRead n e u v) (F.stepRead n e u' v') := by
  let h := F.C.jarLeague
  have hpair {A} (a b) : Balanced (F.C.ghz A 0 a) (F.C.ghz A 0 b) :=
    (h.balanced_ghz _ _ _).symm.trans (h.balanced_ghz _ _ _)
  exact (((hpair ..).pack (hpair ..)).run _).run _

lemma stepRead_sq (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 ≤ u') (hv' : 0 ≤ v') :
    dist (F.stepRead n e u v) (F.stepRead n e u' v') ^ 2 =
      F.unit n ^ 2 * ((u - u') ^ 2 * width L + (v - v') ^ 2 * width H) := by
  let h := F.C.jarLeague
  have hh := ((h.balanced_ghz (F.page n L) 0 (F.k * u)).symm.trans
    (h.balanced_ghz _ 0 (F.k * u'))).sq_pack_left
    (F.C.ghz (F.page n H) 0 (F.k * v)) (F.C.ghz (F.page n H) 0 (F.k * v'))
  have hp := F.k_pos.le
  rw [stepRead, stepRead, dist_run, dist_run, hh,
    h.dist_ghz_sq (F.warm_page ..) (mul_nonneg hp hu) (mul_nonneg hp hu'),
    h.dist_ghz_sq (F.warm_page ..) (mul_nonneg hp hv) (mul_nonneg hp hv'),
    unit_sq, rate_page, rate_page]
  ring

lemma stepRead_sq_zero (hu : 0 ≤ u) (hv : 0 ≤ v) :
    dist (hallO _ _) (F.stepRead n e u v) ^ 2 =
      F.unit n ^ 2 * (u ^ 2 * width L + v ^ 2 * width H) := by
  simpa only [stepRead_zero, zero_sub, even_two.neg_pow] using
    F.stepRead_sq n e le_rfl le_rfl hu hv

lemma stepRead_chord (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : 0 ≤ u') (hv' : 0 ≤ v') (t : I) :
    chord (F.stepRead n e u v) (F.stepRead n e u' v') t =
      F.stepRead n e ((1 - t) * u + t * u') ((1 - t) * v + t * v') := by
  have a := unitInterval.nonneg t
  have b := unitInterval.one_minus_nonneg t
  have p := add_nonneg (mul_nonneg b hu) (mul_nonneg a hu')
  have q := add_nonneg (mul_nonneg b hv) (mul_nonneg a hv')
  symm
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg a dist_nonneg)
    rw [stepRead_sq _ _ _ p q hu hv, mul_pow, stepRead_sq _ _ _ hu hv hu' hv']
    apply le_of_eq; ring
  · apply le_of_sq_le_sq _ (mul_nonneg b dist_nonneg)
    rw [stepRead_sq _ _ _ p q hu' hv', mul_pow, stepRead_sq _ _ _ hu hv hu' hv']
    apply le_of_eq; ring

lemma stepRead_shorten (hu : 0 ≤ u) (hv : 0 ≤ v) (t : I) :
    chord (hallO _ _) (F.stepRead n e u v) t = F.stepRead n e (t * u) (t * v) := by
  simpa only [stepRead_zero, mul_zero, zero_add] using
    F.stepRead_chord n e le_rfl le_rfl hu hv t

lemma stepRead_straight (hu : 0 ≤ u) (hv : 0 ≤ v) :
    HodgeBounds.AnnularComparison.Rect.Straight (fun t => F.stepRead n e (t*u) (t*v)) where
  balanced _ _ := stepRead_balanced ..
  dist_eq ht ht' := by
    simp only [zero_mul, one_mul, stepRead_zero]
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [stepRead_sq _ _ _ (mul_nonneg ht hu) (mul_nonneg ht hv)
      (mul_nonneg ht' hu) (mul_nonneg ht' hv),
      mul_pow, sq_abs, F.stepRead_sq_zero _ _ hu hv]
    ring

lemma stepRead_straight_high (hv : 0 ≤ v) :
    HodgeBounds.AnnularComparison.Rect.Straight (fun t => F.stepRead n e 0 (t*v)) := by
  simpa only [mul_zero] using F.stepRead_straight n e le_rfl hv

end ThermalInput

namespace HodgeBounds.AnnularComparison.Rect

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}] {C : PriceSystem ι} {E : Safe C.mood}
    (S : Mask (Safe C.mood))

lemma balanced_put {x y : Hall C E} (h : Balanced x y) :
    Balanced (AuxiliaryCompletion.put S x) (AuxiliaryCompletion.put S y) :=
  balanced_map h (AuxiliaryCompletion.isometry_put _) (AuxiliaryCompletion.isometry_put _) (AuxiliaryCompletion.put_pack S)

lemma Straight.put {x : ℝ → Hall C E} (h : Straight x) :
    Straight (fun t => AuxiliaryCompletion.put S (x t)) :=
  h.map (AuxiliaryCompletion.isometry_put _) (AuxiliaryCompletion.isometry_put _) (AuxiliaryCompletion.put_pack S)

end HodgeBounds.AnnularComparison.Rect

/-!
## Instance pins

These are just to root the actual instances jointly.
-/

namespace HodgeBounds.AnnularComparison.Rect

structure GeometryKit {ι : Type} {m : ValuedScale ι} (X : Safe m → Type*) where
  [wires : Wires X]
  [metric : ∀ A, MetricSpace (X A)]
  [rig : IsometricGates X]
  [lattice : ∀ A, Lattice (X A)]
  [book : ∀ A, OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Book (X A)]
  [priced : ∀ A, OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Priced (X A)]
  [space : ∀ A, OAI.NumberTheory.Transcendence.Schanuel.CAT.Space (X A)]
  [complete : ∀ A, CompleteSpace (X A)]

def kitHall {ι : Type} [OperatorBounds] (C : PriceSystem ι) : GeometryKit (Hall C) where

def kitSalon {ι : Type} [OperatorBounds] [Stabilize.{1,1}] (C : PriceSystem ι) (S : Mask (Safe C.mood)) :
    GeometryKit (AuxiliaryCompletion C S) where

end HodgeBounds.AnnularComparison.Rect
end OAI.NumberTheory.Transcendence.PeriodBounds
