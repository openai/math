module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ParallelBase
public import OAI.NumberTheory.Langlands.SightLocal
public import OAI.ArithmeticGeometry.Langlands.Adic.Drift.Trial.TrialTest
public import OAI.NumberTheory.Langlands.EN.JAction.Action

/-!
# Passive recorders from thick lifts, enhanced with probe representation

A runtime simulates cabinet probe paths in the original thick geometry.
There they have tight lift and raw representatives good whenever raw
probe evaluations are good.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight
open EN ArithmeticGeometry.Langlands.Adic

namespace Recorder.Local

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS.Stage C n}
  {W : World Thick.kit V} {F}
  [Env] {p : ℕ} [Fact p.Prime] {k : ℝ}
  {Gs : ℕ → Geo finiteKit} [∀ j, Control (Gs j)] [∀ j, Split (Gs j)]
  [LiftGeo.SolidAPI]
  {ρ : ℝ} {R : Recorder T ρ} {v : V}
  (D : R.Local v p)
  (L : Lift W S F) (f : LMS.Resize (S := S.L v) 0 k (T.L v))
  (m : GeoUL Thick.family.lens thickDiv Gs (W.loc v))
  (chip : ∀ j s, WChip (Gs j) p .base s)
  (iso : ∀ A, Row.Iso (F.row (spool A)) (R.reg.row A))
  {Ω : Type} [Finite Ω] [Nonempty Ω] (Ξ : Type) [Finite Ξ] [Nonempty Ξ]
  {d : Drift p} (q : d.Trial) (z : Probe Ω d) (t : ℝ)

local notation "A" => Lab.ofFinite (Ω × Ξ)

structure Run where
  y : q.Ω → State (W.loc v) (spool A)
  raw (j : ℕ) : q.Ω → State (Gs j) (copies j A)
  vanish (j x) : raw j (.inr (.inr x)) = 0
  terminal (j) {x y : q.U} {E : ℝ} (ht : t ≤ E) (h : z.Same E x.val y.val) :
    raw j (.inr (.inl x)) = raw j (.inr (.inl y))
  good (j) {H : Submodule ℝ (q.Ω → ℝ)} (a : JAction (Gs j) H)
    (h : ∀ (z' : Probe Ω d) (t' : ℝ), 0 ≤ t' →
      a.good (fun ω => z'.ray (chip j _) (q.pt ω) (t' * q.τ ω))) :
    a.good (raw j)
  rep (ω) : m.Rep (fun j => raw j ω) (y ω)
  tight (ω) : (L.loc v).Tight (y ω)
  path (ω) : (T.L v).act (iso A) (f ((L.loc v).map (y ω))) =
    (D.cab Ω Ξ).path z (q.pt ω) (t * q.τ ω)

structure Runtime where
  iso (B) : Row.Iso (F.row (spool B)) (R.reg.row B)
  run {Ω : Type} [Finite Ω] [Nonempty Ω] (Ξ : Type) [Finite Ξ] [Nonempty Ξ]
    {d : Drift p} (q : d.Trial) (z : Probe Ω d) (t : ℝ) (ht : 0 ≤ t) :
    D.Run L f m chip iso Ξ q z t

end Recorder.Local

/-- With local chips, the recorder admits a compatible local enhancement
simulating probes at the original stage. -/
class ParallelPlus : Prop where
  recorder
    {V : Type} {n : V → ℝ}
    {C : Ac.{0}} [Tensor C] [Rows C] {S T : LMS.Stage C n}
    {W : World Thick.kit V} [WorldLaw W] {F}
    (L : Lift W S F)
    {Gs : ℕ → Geo finiteKit} [∀ j, IsCone (Gs j)]
    (m : GeoUL Thick.family.lens thickDiv Gs W.gen)
    (rate : ∀ j A, (Gs j).rate A = logCard A)
    {k : ℝ} (f : LMS.Resize (S := S.G) 0 k T.G)
    (hd : ∀ {A} (x : S.G A), S.ht.d x = 0 → T.ht.d (f x) = 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    [Env] {p : ℕ} [Fact p.Prime] [LiftGeo.SolidAPI]
    (v : V) (f' : LMS.Resize (S := S.L v) 0 k (T.L v))
    (hsolar : ∀ {A} (x : S.G A), f' (S.R v x) = T.R v (f x))
    {Gs' : ℕ → Geo finiteKit} [∀ j, Control (Gs' j)] [∀ j, Split (Gs' j)]
    (m' : GeoUL Thick.family.lens thickDiv Gs' (W.loc v))
    (rate' : ∀ j A, (Gs' j).rate A = logCard A)
    (chip : ∀ j s, WChip (Gs' j) p .base s) :
    ∃ (R : Recorder T ρ) (D : R.Local v p), Nonempty (D.Runtime L f' m' chip)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
