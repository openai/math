module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaInput

/-!
# Follow-through on *Arithmetic estimates* §F.14

This builds on earlier heat comparison estimates.
Enlarge as in L12939: from a D.2 arena alphabet register field,
append an arbitrary constant spectator state in a reel register.
Same cost, walk and flow are the images. Literally on canonical
restrictions.
Also: uniform Lip reference, and homogeneity preservation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat OAI.NumberTheory.Transcendence.Schanuel Circuit CAT StateSpace
open scoped UpperHalfPlane NNReal Alphabet

namespace Touchdown

section

variable [Digit]

/-- Enlarging an alphabet field, all heat walks and costs. -/
structure Copies (R : LevelThreeModel) (hc : Coast R.g R.p)
    {A : Arena} {X : Type} [Alphabet X] (ρ : deck R.p →* Equiv.Perm X)
    {Y : Type 1} [MetricSpace Y] [Space Y] [WSpace Y] (σ : deck R.p →* (Y ≃ᵢ Y))
    (i : A X → Y) (f : ℍ → A X) : Prop where
  [complete : CompleteSpace Y]
  [disk : DiskSpace Y]
  [pure : PureSpace Y]
  iso : Isometry i
  wet : WMap i
  intertwines (γ x) : i (run (ρ γ) x) = σ γ (i x)
  ready : Ready (k := .hyp) R.g (A.tariff X) (A.monodromy ρ)
  left {B : Form (A X)} (hB : B.Valid)
    (preserves : ∀ γ, B.MapsTo B (A.monodromy ρ γ)) :
    Ready (k := .hyp) R.g B (A.monodromy ρ)
  right {B : Form Y} (hB : B.Valid) (preserves : ∀ γ, B.MapsTo B (σ γ)) :
    Ready (k := .hyp) R.g B σ
  walks {r : ℝ} (hr : 0 < r) (m : ℕ) :
    walk (k := .hyp) r m (i ∘ f) = i ∘ walk (k := .hyp) r m f
  flows {s : ℝ} (hs : 0 ≤ s) :
    flow (k := .hyp) (i ∘ f) s = i ∘ flow (k := .hyp) f s
  enlarged : (Expo.shore R.g hc).Tame σ (i ∘ f)
  cost : (Expo.shore R.g hc).cash (i ∘ f) = A.price R.p f
  evolved {s : ℝ} (hs : 0 ≤ s) : A.House R.g ρ (flow (k := .hyp) f s)

/-- Enlarge by appending a spectator in a single register. -/
def adjoin [OriginalSpaceLaws] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    {Q : Reel F.sea.Reg} (y : F.room Q)
    {X : Type} [Alphabet X] (x : F.A X) :
    F.room (F.old X ◇ Q) :=
  F.R.embed x ⊠ y

abbrev bandPerm (R : LevelThreeModel) (ι : Type) [Finite ι] (n : ℕ) :
    deck R.p →* Equiv.Perm (box (ι × Bool) n) :=
  (R.mon_rep ι).labels (.radius n)

def band {A : Arena} {ι : Type} [Finite ι] (f : ℍ → ComplexState A .unit ι) (n : ℕ) :=
  fun z => (f z).rho n

def reference (A : Arena) [A.Fold] (ι : Type) [Finite ι] : ℍ → ComplexState A .unit ι :=
  CuspComparison.constellation ι (marker A .unit).toComplex
end

end Touchdown
open Touchdown

structure TouchdownClaim : Prop where
  coast (R : LevelThreeModel) : Coast R.g R.p
  marker_bound (ι : Type) [Finite ι] :
    ∃ L : ℝ≥0, ∀ R : LevelThreeModel, ∃ C : ℝ,
      ∀ [Digit] (A : Arena) [A.FlagInterpolation] [A.Fold] [A.Spry],
        let b := reference A ι
        b UpperHalfPlane.I = cfamily (fun _ => (marker A .unit).toComplex) ∧
        Balanced b ∧
        LipschitzWith L b ∧
        ∀ n, A.price R.p (band b n) ≤ C
  in_band [Digit] (R : LevelThreeModel) {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {ι : Type} [Finite ι] {f : ℍ → ComplexState A .unit ι}
      (bal : Balanced f) (lip : LocallyLipschitz f) :
    AdmissibleBalancedField R f ∧
    (∀ {r : ℝ}, 0 < r → ∀ m, Balanced (walk (k := .hyp) r m f)) ∧
    (∀ {s : ℝ}, 0 ≤ s → Balanced (simmer f s)) ∧
    (∀ n, A.House R.g (bandPerm R ι n) (band f n))
  copies [Digit] [OriginalSpaceLaws] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
      (Q : Reel F.sea.Reg) (R : LevelThreeModel)
      {X : Type} [Alphabet X] (ρ : deck R.p →* Equiv.Perm X) :
    ∃ σ : deck R.p →* (F.room (F.old X ◇ Q) ≃ᵢ F.room (F.old X ◇ Q)),
      (∀ γ x, σ γ x = run (F.oldMap (ρ γ) ⨷ idG) x) ∧
      ∀ y : F.room Q, ∀ f : ℍ → F.A X, F.A.House R.g ρ f →
        Copies R (coast R) ρ σ (adjoin F y) f

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
