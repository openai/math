module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShines
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCusp
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeOrigin

/-!
# Survival of a marked class: statement

Given a cusp witness, the special class at the center extends to a
closed disk, and the extension is nonzero on all the ordinary fibers
there. Nonvanishing already holds on restriction to the origin slot
(i.e. the empty face).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-! ## Origin test -/

open Betti

/-- The class stays nonzero on projection to the first slot, rationally. -/
def Bright {C : Type*} [Category* C] {F : Cube ι ⥤ C} {D : C ⥤ TopCat.{0}} {i : ℤ}
    (x : (Cube.cell F).HS D ℤ i) : Prop :=
  (post (D.obj (F.obj Cube.empty)) (Int.castRingHom ℚ).toAddMonoidHom).H i
    ((Cube.toOrigin F (via D ℤ)).H i x) ≠ 0

section
variable {C : Type*} [Category* C] {F : Cube ι ⥤ C} {D : C ⥤ TopCat.{0}} {i : ℤ}

lemma bright_iff (x : (Cube.cell F).HS D ℤ i) :
    Bright x ↔ Cell.pullS D ℚ i (Cube.fromOrigin F)
      ((Cube.cell F).postS D i (Int.castRingHom ℚ).toAddMonoidHom x) ≠ 0 := by
  let e := Cx.isoHEquiv (Cell.cohSingleIso (via D ℚ) (F.obj Cube.empty)) i
  rw [← map_ne_zero_iff e e.injective]
  rw [Cell.postS_apply]
  have z (y) : e (Cell.pullS D ℚ i (Cube.fromOrigin F) y) =
      (Cube.toOrigin F (via D ℚ)).H i y := by
    rw [← Cube.pull_fromOrigin, Cx.comp_H]
    rfl
  rw [z, Shell.Hsq (Cube.toOrigin_nat ..)]
  rfl

end

abbrev closedDisk (d : ℝ) := Metric.closedBall (0 : ℂ) d

def Beacon.ShinesBright
    {F : Cube ι ⥤ SFT (Sp ℚ[X])} {r : ℕ} (b : Beacon F r)
    (d : ℚ[X]) {U : Set ℂ} (hz : 0 ∈ U) (x : (Cube.cell F).probeB (qProbe U) ℤ r) :
    Prop :=
  b.Shines hz x ∧ ∀ z : U, (qProbe U z).toRingHom d ≠ 0 →
    Bright ((Cube.cell F).evB ℤ r (qProbe U) z rfl x)

lemma Beacon.ShinesBright.res
    {F : Cube ι ⥤ SFT (Sp ℚ[X])} {r : ℕ} {b : Beacon F r}
    {d : ℚ[X]} {U V : Set ℂ} {hz : 0 ∈ U} {x : (Cube.cell F).probeB (qProbe U) ℤ r}
    (h : b.ShinesBright d hz x) (hv : 0 ∈ V) (i : V ⊆ U) :
    b.ShinesBright d hv ((Cube.cell F).resB ℤ r (qProbe V) (qProbe U)
      (ContinuousMap.inclusion i) (fun _ => rfl) x) := by
  refine ⟨h.1.res hv i, fun z e => ?_⟩
  erw [Cell.evB_resB]
  exact h.2 _ e

/-- Nonvanishing at a measuring cusp as in Paper 1 §M. -/
class Survival : Prop where
  disk {ι : Type} [LinearOrder ι] [Fintype ι] {F : Cube ι ⥤ SFT (Sp ℚ[X])}
    (proj : ∀ i, IsProjective (F.obj i).π)
    {r : ℕ} {b : Beacon F r} {d : ℚ[X]} {T : SchFT ℚ}
    (projT : IsProjective T.π)
    (w : CuspWitness b d T) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ hz : 0 ∈ closedDisk ε, ∃ x, b.ShinesBright d hz x

namespace Stage
variable (S : Stage)

/-- The class viewed on the fiber at a, still on the affine-chart cell. -/
abbrev flash {A : Type} [CommRing A] (x : S.BeamSpace A) :=
  (S.atChart S.C.aff).evB A S.r (qProbe S.region) ⟨S.a, S.anchor_region⟩
    (s := Sp.qLine S.a) rfl x

lemma of_survival {U : Set ℂ} (hz : 0 ∈ U)
    (x : (S.atChart S.C.aff).probeB (qProbe U) ℤ S.r)
    (h : S.beacon.ShinesBright S.C.d hz x) (i : S.region ⊆ U) :
    ∃ y : S.BeamSpace ℤ, S.Beam y ∧ Bright (S.flash y) := by
  have g := h.res S.zero_region i
  refine ⟨_, g.1, g.2 ⟨S.a, S.anchor_region⟩ ?_⟩
  change (Sp.qLine S.a).toRingHom S.C.d ≠ 0
  rw [Sp.qLine_apply, Sp.toRingHom_pt]
  exact (S.on_complex S.base.anchor).ne_zero

end Stage

open Filter Topology

lemma Survival.eventually [Survival]
    {J : Type} [Fintype J] {n r : ℕ}
    (C : NcfLine (Cube (Fin n)) J ℚ) (b : C.Beacon r)
    {T : SchFT ℚ} (projT : IsProjective T.π) (w : CuspWitness b C.d T) :
    ∀ᶠ a in 𝓝[>] 0, ∀ ha : C.Anchors a,
      let S : Stage := { n := n, ι := J, C := C, r := r, beacon := b, a := a, anchor := ha }
      ∃ y : S.BeamSpace ℤ, S.Beam y ∧ Bright (S.flash y) := by
  obtain ⟨ε, hp, hz, x, hx⟩ := Survival.disk (C.projective_chart C.aff) projT w
  have ht : Tendsto (fun a : ℚ => 3 * (a : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_const (y := (3:ℝ))).mul Rat.continuous_coe_real
      |>.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with a h
  intro ha S
  exact S.of_survival hz x hx (Metric.closedBall_subset_closedBall h.le)

end OAI.NumberTheory.Transcendence.MumfordTate.M
