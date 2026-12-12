module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.BitTests

/-!
# The real linear action (*Arithmetic estimates* §E.3) — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

/-- Entrywise moderator with exponential range `K`. -/
def Moderate {𝕜 : Type} [NormedField 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : ℝ) (g : Matrix ι ι 𝕜) : Prop :=
  g.det ≠ 0 ∧ (∀ i j, ‖g i j‖ ≤ Real.exp K) ∧ ∀ i j, ‖g⁻¹ i j‖ ≤ Real.exp K

class ActLaw : Prop where
  act_one [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (x : StateSpace A t ι) : x.act 1 = x
  act_mul [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g h : Matrix ι ι ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (x : StateSpace A t ι) :
    x.act (g * h) = (x.act h).act g
  isometry_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) : Isometry (act g : StateSpace A t ι → _)
  wMap_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) : WMap (act g : StateSpace A t ι → _)
  continuousAt_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (p : Matrix ι ι ℝ × StateSpace A t ι) (h : p.1.det ≠ 0) :
    ContinuousAt (Function.uncurry act) p
  localized_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.Localized) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).Localized
  length_act [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {x : StateSpace A t ι} (hx : x.Localized) {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) :
    (x.act g).length = x.length - t.width * Real.log ‖g.det‖
  act_perm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (e : Equiv.Perm ι) (x : StateSpace A t ι) :
    x.act ((1 : Matrix ι ι ℝ).submatrix e.symm id) = x.reindex e
  act_positive_scalar [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (s : ℝ) (x : StateSpace A t ι) :
    x.act ((Real.exp s) • (1 : Matrix ι ι ℝ)) = x.dial s

class ActBlockLaw : Prop where
  act_reindex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℝ} (hg : g.det ≠ 0) (e : ι ≃ κ) (x : StateSpace A t ι) :
    (x.reindex e).act (Matrix.reindex e e g) = (x.act g).reindex e
  act_tensor [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (x.tensor y).act (Matrix.fromBlocks g 0 0 h) = (x.act g).tensor (y.act h)
  act_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : κ → Matrix ι ι ℝ} (hg : ∀ i, (g i).det ≠ 0) (x : κ → StateSpace A t ι) :
    (pile x).act ((Matrix.blockDiagonal g).submatrix Prod.swap Prod.swap) =
      pile (fun i => (x i).act (g i))

class ModerateLaw : Prop where
  act_close [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {g : Matrix ι ι ℝ}, Moderate (K * max 1 S) g → (x.act g).Close b S

class IntegerLaw : Prop where
  restrict_int [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℤ} (hg : IsUnit g.det) (J : Region) (x : StateSpace A t ι) :
    (x.act (g.map Int.cast)).restrict (J.all ι) =
      run (J.aut hg).toEquiv (x.restrict (J.all ι))
  restrict_ticks [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (c : ι → ℤ) (B : DigitBand ι) (x : StateSpace A t ι) :
    (x.act (Matrix.diagonal (fun i => tick (c i)))).restrict (B.shift c) =
      run (B.slide c).toEquiv (x.restrict B)
  ticks_step [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      (c : ι → ℤ) (x : StateSpace A t ι) (d : ι → ℤ) :
    dist (x.act (Matrix.diagonal (fun i => tick (c i)))).val (AmbientSpace.steps A t (d+c)) =
      dist x.val (AmbientSpace.steps A t d)

class RunLaw : Prop where
  implement [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : |g.det| = 1) {p} (hp : BatchCode g p) (x : StateSpace A t ι) :
    Tendsto (fun n => AmbientSpace.embed t (run (p n) (x.rho n))) atTop (𝓝 (x.act g).val)

class RateLaw : Prop where
  implement_rate [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {n}, b.Ready S n → ∀ {g : Matrix ι ι ℝ}, |g.det| = 1 →
          ∀ p : Equiv.Perm (box ι n), Implements K g p →
            dist (AmbientSpace.embed t (run p (x.rho n))) (x.act g).val ≤ b.fee n
  batch_code [Digit] {ι : Type} [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℝ} (hg : |g.det| = 1) : BatchCode g (code g)

class IdentityLaw : Prop where
  identity_rate [Digit] {ι : Type} [Fintype ι] [DecidableEq ι] (w : ℝ) (a : Bond) (K : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
        ∀ {n}, b.Ready S n →
          (∀ p, Implements K 1 p →
            dist (run p (x.rho n)) (x.rho n) ≤ b.fee n) ∧
          (∀ {Y : Type} [Alphabet Y] (p : Y → Equiv.Perm (box ι n)), (∀ y, Implements K 1 (p y)) →
            ∀ q : Equiv.Perm (Y × box ι n), (∀ y z, q (y,z) = (y, p y z)) →
              dist (run q (A.anchor Y t.u ⊠ x.rho n)) (A.anchor Y t.u ⊠ x.rho n) ≤ b.fee n)

export ActLaw (act_one act_mul isometry_act wMap_act continuousAt_act localized_act
  length_act act_perm act_positive_scalar)
export ActBlockLaw (act_reindex act_tensor act_pile)
export ModerateLaw (act_close)
export IntegerLaw (restrict_int restrict_ticks ticks_step)
export RunLaw (implement)
export RateLaw (implement_rate batch_code)
export IdentityLaw (identity_rate)

class ActionFacts : Prop where
  actLaw : ActLaw
  actBlockLaw : ActBlockLaw
  moderateLaw : ModerateLaw
  integerLaw : IntegerLaw
  runLaw : RunLaw
  rateLaw : RateLaw
  identityLaw : IdentityLaw

attribute [instance] ActionFacts.actLaw ActionFacts.actBlockLaw ActionFacts.moderateLaw
  ActionFacts.integerLaw ActionFacts.runLaw ActionFacts.rateLaw ActionFacts.identityLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
