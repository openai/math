module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FullArray
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.InnovationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranchOps

/-!
# Halo proof
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch Circuit Window Pitch.Stock Filter Topology

variable {ι K : Type} [Field K] [OperatorBounds] [Stabilize.{1,1}]
variable {F : Pod ι} {c : Pitch F} {s : c.Stock}
variable {a : PrescribedBranch K} {w : Board ι}

namespace PrescribedBranch

variable {X : Safe F.C.mood}
variable (hw : Cheap F.W.toPace w.all) (ha : Cheap F.W.toPace a.array)

include hw ha in
public lemma Shell.unique {x} {y z : s.P (w.Belt F ◇ a.Tile F ◇ X)}
    (h : a.Shell w x y) (k : a.Shell w x z) : y = z := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨g',hg',k⟩ := k
  have e : g = g' :=
    funext fun l => (arrayLaws _ _ _ ha).unique (hg l) (hg' l)
  subst g'
  exact (arrayLaws _ _ _ hw).unique h k

include hw ha in
private lemma garden_exists {f : Spin → s.P X} (hf : Continuous f)
    (z : ∀ i, w.all i → a.Lists) : ∃ y, a.Garden w f z y := by
  choose g hg using fun θ : a.Lists =>
    (compactArrayLaws (A := a.Tile F) (fun _ => θ) ha).exists_array _ hf
  have cg : Continuous g := by
    apply UniformContinuous.continuous
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,d⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) _ (half_pos he)
    refine ⟨δ,hδ,fun θ θ' h => lt_of_le_of_lt
      ((arrayLaws _ _ _ ha).dist_le (hg θ) (hg θ') (fun j => ?_))
      (half_lt_self he)⟩
    refine (d (lt_of_le_of_lt ?_ h)).le
    exact le_of_tendsto' (Tendsto.dist
      (F.b.U.map _).le_nhds_lim (F.b.U.map _).le_nhds_lim)
      fun i => dist_le_pi_dist ..
  obtain ⟨y,h⟩ := (compactArrayLaws (A := w.Belt F) z hw).exists_array _ cg
  exact ⟨y,g,cg,hg,h⟩

private lemma Garden.shell {f : Spin → s.P X} {z y}
    (h : a.Garden w f z y) (x : a.Layers w Spin)
    (lim : ∀ l j, Tendsto (fun i => z i (l i) (j i)) F.b.U (𝓝 (x l j))) :
    a.Shell w (fun l j => f (x l j)) y := by
  obtain ⟨g,_,hg,k⟩ := h
  refine ⟨_,fun l => ?_,k⟩
  let t := F.b.U.map (fun i => z i (l i)) |>.lim
  have ct : Tendsto (fun i => z i (l i)) F.b.U (𝓝 t) := (F.b.U.map _).le_nhds_lim
  have e : pick F.b.U a.array (fun _ => t) f = fun j => f (x l j) := by
    funext j
    apply congrArg f
    rw [eq_comm, ← dist_le_zero, ← dist_self t]
    exact le_of_tendsto_of_tendsto' ((lim l j).dist (F.b.U.map _).le_nhds_lim)
      (ct.dist tendsto_const_nhds) fun i => dist_le_pi_dist _ _ _
  dsimp only
  exact e ▸ hg t

variable (s X)
include hw ha in
private lemma glow : a.Glow w X s where
  unique := Shell.unique hw ha
  band_limit h ω π l j := a.ang_tendsto w _ _ h l _
  garden hf t _ h ω π y := by
    have lim l (j : Index (a.array (ι := ι))) := a.ang_tendsto w _ ω h l (fun i => π i (j i))
    refine ⟨fun k => k.shell _ lim, fun hy => ?_⟩
    obtain ⟨z,k⟩ := garden_exists hw ha hf (a.band w t ω π)
    rw [hy.unique hw ha (k.shell _ lim)]
    exact k
  passive k _ _ h _ z := by
    obtain ⟨g,hg,k⟩ := k
    exact ⟨_,fun l => (arrayLaws _ _ _ ha).tensor h z (hg l),
      (arrayLaws _ _ _ hw).tensor h z k⟩
  cancel h _ z y y' p := by
    rw [w.attach_I, w.attach_I, (h.iso_attach_right _).dist_eq]

end PrescribedBranch

namespace Optic

variable {X : Reg ι}

private lemma parse (s : c.Stock) (o : Optic F a w X) (x : a.Layers w (F.H X))
    (hw : Cheap F.W.toPace w.all) (ha : Cheap F.W.toPace a.array)
    (fan : Fan (F.ok (X := a.array.prod X))
      (fun l j => (x l j).toCell) o.A.toCell) :
    ∃ y, o.Viewfinder s x y := by
  let B := w.Belt F
  let X' := F.safe X
  let A := a.Tile F
  let Y := A ◇ X'
  let g : B.post ◇ Y.post ⇝ B.post ◇ Y.post := dftGate w.N ⨷ idG
  let y : Hall F.C (B ◇ Y) := run (X := Hall F.C) (AdmissibleGate.ofDoor (invG g)) o.A
  have e : y.toCell = run (X := Cell F.W) (invG g) o.A.toCell :=
    Zone.toCell_run (AdmissibleGate.ofDoor (invG g)) o.A
  obtain ⟨z,n,hz⟩ := (windowInequalities.laws s w Y).modes_solo y
  have n' : z = o.A := by
    apply Zone.isometry_toCell.injective
    rw [hz, e]
    exact run_inv' (X := Cell F.W) g _
  subst z
  obtain ⟨z,k,hz⟩ := (windowInequalities.laws s w Y).probeAt_solo w.mid o.A
  have k' : w.I w.mid (s.solo y) = s.solo z := by rw [Board.I, n]; exact k
  refine ⟨s.solo y, ?_, n, ⟨_,k',hz⟩,?_⟩
  · obtain ⟨c,h,row⟩ := fan
    choose f ef using fun l => (h l).2
    have eq : (fun l => (f l).toCell) = c := funext ef
    subst c
    exact ⟨fun l => s.solo (f l), fun l =>
      (arrayLaws s A X' ha).solo ((h l).1),
      (arrayLaws s B Y hw).solo (by rw [StageSpool,e]; exact row)⟩
  · have iso : Isometry (s.solo (X := w.Rack F ◇ Y)) := Whole.iso_solo _ _
    rw [k', copies_solo, copies_solo, iso.dist_eq, ← Zone.dist_toCell, hz]
    rfl

end Optic

omit [OperatorBounds] [Stabilize.{1,1}] in
public theorem halo : Halo where
  glow _ _ _ _ hw ha := PrescribedBranch.glow _ _ hw ha
  parser := Optic.parse

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
