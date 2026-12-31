module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet

/-!
# Uniqueness in unit distance of redeemed coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Terrain Filter
open scoped _root_.Topology

variable {I : Type} [GenericKit.{0}]

namespace Lease

variable {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type} {c : Capsule C sites} {L : Lease c} {U : UFrame I} {u : ℝ}
  {x y : ∀ i, Sb (gen _ (c.bundle i))}

lemma Redeemable.tendsto_gap (h : L.Redeemable U u)
    (p : L.Redeems U u x) (q : L.job.Strong U u y) :
    Tendsto (fun i => gap (x i) (y i) / L.job.unit i) U.f (𝓝 0) := by
  have t := p.1.rank.sub (h.redeems_inf p q).1.rank
  rw [sub_self] at t
  refine t.congr' (Eventually.of_forall fun i => ?_)
  exact (sub_div _ _ _).symm

lemma Redeemable.tendsto_rdist (h : L.Redeemable U u)
    (p : L.Redeems U u x) (q : L.Redeems U u y) :
    Tendsto (fun i => rdist (x i) (y i) / L.job.unit i) U.f (𝓝 0) := by
  have t := (h.tendsto_gap p q.2).add (h.tendsto_gap q p.2)
  rw [add_zero] at t
  exact t.congr' (Eventually.of_forall fun _ => (add_div _ _ _).symm)

end Lease

namespace Terrain

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [VelocityKit.{0}]
  {U : UFrame I}
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {j : ℕ}
  {T : I → Terrain l y} {t : Terrain l y} {z : I → Badge → ℕ} {A : Badges}
  {f : Fleck (fun i => (T i).venue) j} {u : ℝ}

lemma lease_unit (i) :
    (lease o T t z A f).job.unit i =
      (T i).unit B.gears (A.withZoom (z i)) :=
  congrArg (fun p => p.unit) (annuity_eq o T t z A f i)

lemma tendsto_signet
    (h : (lease o T t z A f).Redeemable U u) (ne : A.Nonempty)
    (v : Flight U A Badge.chip (fun i => (lens (z i)).micro))
    {x : ∀ i, o.Cuts S (A.withZoom (z i))}
    (p : (lease o T t z A f).Redeems U u x) :
    Tendsto (fun i =>
      rdist (x i) (signet o (T i) f.blot (f.center i) u (A.withZoom (z i))) /
      (T i).unit B.gears (A.withZoom (z i))) U.f (𝓝 0) := by
  refine (h.tendsto_rdist p (signet_redeems h ne v)).congr' ?_
  exact Eventually.of_forall fun i => congrArg (_ / ·) (lease_unit i)

end Terrain

end OAI.NumberTheory.Langlands.LatticeModifications
