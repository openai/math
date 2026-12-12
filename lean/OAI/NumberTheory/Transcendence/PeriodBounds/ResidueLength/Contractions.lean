module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Backdraft

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Arena
open scoped Alphabet NNReal

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  (X : Type) [Alphabet X]

/-- `Y,X`, input and output. -/
abbrev Air := F.fresh X ◇ F.old X
abbrev Ash := F.old X ◇ F.old X

def cold : Ray (F.room (Air F X)) where
  path t := F.tile X 0 0 ⊠ F.beam X (-(t : ℝ))
  speed := √(width X)
  dist_eq s t := by
    rw [dist_pack_left]
    exact (F.beamLine X).neg.dist_eq s t

def hot (T : ℝ≥0) : F.room (Air F X) :=
  F.tile X 0 T ⊠ F.beam X T

def b (T : ℝ≥0) (z : F.room (Air F X)) :=
  (cold F X).bus z - (cold F X).bus (hot F X T)

abbrev pagePair (n : ℕ) := F.page n X ◇ F.page n X

abbrev bed (j : F.J) : ℝ≥0 :=
  ⟨-F.bottom j, neg_nonneg.mpr (F.bottom_nonpos j)⟩

variable [AddCommGroup X]

def key : F.old X ◇ F.fresh X ⇝ Air F X :=
  F.oldTileKey X X Equiv.addLeft ⨟ swapG

def z (T : ℝ≥0) (x : F.A X) : F.room (Air F X) :=
  run (key F X) (F.R.embed x ⊠ F.tile X 0 T)

def move (s T : ℝ≥0) (x : F.A X) :=
  (cold F X).flow s (z F X T x)

/-- X,P → Y,X at a page. -/
def door (n : ℕ) : pagePair F X n ⇝ pagePair F X n :=
  F.keyG n Equiv.addLeft ⨟ swapG

/-- Direction of descending P bottom, with an explicit fixed X. -/
def down (n : ℕ) (a : ℝ≥0) : Ray (Dome F.C F.Bin (pagePair F X n)) where
  path t := run (door F X n)
    (F.flask n X (-(a : ℝ)) 0 ⊠ F.flask n X (-(t : ℝ)) 0)
  speed := F.unit n * √(width X)
  dist_eq s t := by
    have := F.unit_pos n
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_run, dist_pack_left, F.dist_flask_sq _ _
      (neg_nonpos.mpr s.coe_nonneg) (neg_nonpos.mpr t.coe_nonneg)]
    rw [NNReal.dist_eq, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (width_nonneg _)]
    ring

def fall (n : ℕ) (a : ℝ≥0) := (down F X n a).flow a

structure Law (Φ : F.room (Air F X) → F.room (Ash F X)) : Prop where
  paint (n : ℕ) {x : F.room (Air F X)} {y}
    (h : F.Paint n y x) :
    F.Paint n (fun j => fall F X n (bed F j) (y j)) (Φ x)
  contract (x y) : dist (Φ x) (Φ y) ≤ dist x y
  first (s T x y) :
    dist (move F X s T x) (move F X s T y) ≤ dist x y
  zero (T : ℝ≥0) (x : F.A X) (hx : Caps 0 T x) :
    b F X T (z F X T x) = 0
  recovery (s T : ℝ≥0) (h : T ≤ s) (x : F.A X) (hx : Caps 0 T x) :
    Φ (move F X s T x) = F.R.embed x ⊠ F.beam X (T - (s : ℝ))
  no_loss (s T : ℝ≥0) (h : T ≤ s) (x y : F.A X) (hx : Caps 0 T x) (hy : Caps 0 T y) :
    dist (move F X s T x) (move F X s T y) = dist x y

def Conclusions : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (X : Type) [Alphabet X] [AddCommGroup X], ∃ Φ, Law F X Φ

end OAI.NumberTheory.Transcendence.PeriodBounds.Backdraft
