module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IceblinkAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rekindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Cryos.Gale

/-!
# Actual acceleration and deformation probes

A witness for a particular accelerated speed-system (on a Loop) and camera.
This gives:

* a comparison (`Iceblink`),
* literal ultralimit charge criterion,
* programming for incoming probes on this acceleration, on all fitted bands,
* **also producing** deformation probes at qualified charges in full mode.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland
open Emission Supply Pair Illum DG Cryos Lab

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [Db.Law] [BUP.Law]

section

variable {I : Type} {U : UFrame I} [U.CI]
    {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U} {a : O.Scope}
    (d : O.Acc) (k : Mount e g) (r : Illum.Lens g) (u : a.Open)

structure Surface : Prop where
  cert : Nonempty (Iceblink d k r u)
  /-- The ultralimit after a deformation. -/
  limit {z} (hz : z ∈ O.L.tube) :
    let P := O.venue.P.price z
    ∀ Q : I → Price O.C, (∀ i, P.Disp (Q i) (1 / 100)) →
      (∀ i X, (Q i).mass X ≤ 2 * P.mass X ∧ P.mass X ≤ 2 * (Q i).mass X) →
        ∃ m : O.future.MatchesNow Q, ∀ χ,
          Beckons d (fun i X ↦ ((Q i).Z X).re) χ ↔
          ∀ X, χ X = ((O.future.nowPrice Q m.priced).Z (d.obj X)).re
  power {z} (hz : z ∈ O.L.tube)
      {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
      {band : (r.album a).Band p} {b : Budget} :
    let P := O.venue.P.price z
    band.Fits b P → ∀ {χ} {ψ : I → O.C → ℝ},
      (∀ i, Ignited (k.showpiece.action.restrict (U.rankedDiagT f.H)) P (ψ i)) →
      Beckons d ψ χ →
      Powered (f.bank U) ((k.setup r u).booth band b P).station χ

/-- Duo for each component. -/
def Fueled (χ : O.C → ℂ) (z : O.ι → ℂ) (L : ℝ) : Prop :=
  let P := O.venue.P.price z
  Duo d k.toCamera P (fun X ↦ (χ X).re) (100 * L) ∧
    Duo d k.toCamera P (fun X ↦ (χ X).im) (100 * L)

end

structure Blizzard : Prop where
  surface {I : Type} {U : UFrame I} [U.CI] {f : Starlight}
      {A : f.S.Request} {F G : Face} {i : (f.S.theme I).Pad U} {c : Seal.Mode}
      {p s} (bright : f.Bright) (ring : Loop.Ringing U f.y p s A F G)
      (fits : Loop.Fits A F G i)
      (x : StarFinder f U F i.data c) {e : Spool f U} (k : Mount e x.focus)
      (r : Illum.Lens x.focus) {a : (f.bare U F i.data c).Scope} (u : a.Open) :
    Surface (f.accel c A F G i) k r u
  returns {I : Type} {U : UFrame I} [U.CI] {f : Starlight}
      {A : f.S.Request} {F G : Face} {i : (f.S.theme I).Pad U}
      {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
      {j : TFun N f.H} {χ h}
      (b : Bora f .full A F G i j χ h) (hc : j.HC)
      (x : StarFinder f U F i.data .full) {e : Spool f U} (k : Mount e x.focus)
      (r : Illum.Lens x.focus) {a : (f.bare U F i.data .full).Scope} (u : a.Open) :
    Surface (f.accel .full A F G i) k r u ∧
      ∀ z ∈ F.cone.tube, ∀ L, 0 < L →
        Budgeted (f.bare U F i.data .full).venue.P χ h z L →
        Fueled (f.accel .full A F G i) k χ z L

/-- Taking costs directly from the qualified charge. -/
lemma Blizzard.scaled (w : Blizzard)
    {I : Type} {U : UFrame I} [U.CI] {f : Starlight}
    {A : f.S.Request} {F G : Face} {i : (f.S.theme I).Pad U}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {j : TFun N f.H} {χ n}
    (g : Gale f .full A F G i j χ n) (hc : j.HC) :
    ∀ K, IsCompact K → K ⊆ F.cone.tube →
      ∃ L, 0 < L ∧
        ∀ (x : StarFinder f U F i.data .full) {e : Spool f U} (k : Mount e x.focus)
          (r : Illum.Lens x.focus) {a : (f.bare U F i.data .full).Scope} (u : a.Open),
          Surface (f.accel .full A F G i) k r u ∧
            ∀ z ∈ K, ∀ t : ℝ, 1 ≤ t →
              Fueled (f.accel .full A F G i) k χ (t • z) (L / t ^ n) := by
  intro K kc kh
  obtain ⟨_, b, costs⟩ := g
  obtain ⟨L, hL, co⟩ := costs K kc kh
  refine ⟨_, hL, ?_⟩
  intro x e k r a u
  obtain ⟨surf, ret⟩ := w.returns b hc x k r u
  refine ⟨surf, fun z hz t ht ↦ ?_⟩
  have tpos := one_pos.trans_le ht
  exact ret _ (by
    rw [mem_tube, map_smul]
    exact (mem_tube.mp (kh hz)).smul tpos) _ (by positivity) (co z hz t ht)

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
