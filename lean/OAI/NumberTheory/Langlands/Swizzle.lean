module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI
public import OAI.NumberTheory.Langlands.GradeAccess.Raw
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Swizzle

Some generalities on covariance in the Bake interface.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Combinatorics.Langlands

variable {I : Type} {U : UFrame I} {L : I → Type}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]
    {a : GradeAccess L M} {n : I → ℕ} {s : ∀ i, RankStair (n i) (L i)}
    {f : ∀ i, L i → L i} {D E : ∀ i, Score2 (L i)}

variable [Gr.VelocityKit]

omit [CutOK M] in
theorem Swizzle.vel (p : Swizzle a f) (h : a.Valid U s 1) (hd : Bins.Approx U D)
    (he : ∀ z, ∀ᶠ i in U.f, (E i).ge z = f i ((D i).ge z)) :
    a.vel E = p.raw.mapScore2 (a.vel D) := by
  apply GradeLimit.IsVel.vel_eq
  intro z
  rw [h.congr (he z), ← p.gut (fun i => (D i).ge z)]
  have m : Monotone p.raw := p.raw.monotone
  constructor
  · change (p.raw.mapScore _).gt z ≤ _
    rw [RankHom.gt_mapScore]
    exact m (h.isVel hd z).1
  · exact m (h.isVel hd z).2

/-- Equivariance of playback when visible. -/
theorem Swizzle.play (p : Swizzle a f) (h : a.Valid U s 1) (hd : Bins.Approx U D)
    (hr : a.Ready (a.vel D)) (he : ∀ z, ∀ᶠ i in U.f, (E i).ge z = f i ((D i).ge z)) :
    a.Ready (a.vel E) ∧ a.play E = p.final.mapScore2 (a.play D) := by
  have hw : a.Write (a.vel E) (p.final.mapScore2 (a.play D)) := by
    rw [p.vel h hd he]
    exact fun z => p.write (hr.write z)
  exact ⟨⟨_,hw⟩,hw.send h.toSound⟩

theorem _root_.OAI.NumberTheory.Langlands.GradeAccess.Valid.ready_levels (h : a.Valid U s 1) (hd : Bins.Approx U D)
    (hv : ∀ z, a.Visible (a.gut fun i => (D i).ge z)) : a.Ready (a.vel D) := by
  apply (a.ready_iff h.toSound).mpr
  obtain ⟨k,hk⟩ := h.modeled
  intro z
  rw [(h.isVel hd).ge_eq z, hk.visible_iff]
  refine ⟨⨅ t, ⨅ _ : t < z, k.lift (a.gut fun i => (D i).ge t), ?_⟩
  simp only [k.src.map_iInf, (hk.visible_iff.mp (hv _)).src_lift]

open ArithmeticIntersections

/-- Static endpoints give ready velocities. -/
theorem Cake.Valid.ready_static {g : I → Geo} {κ : ∀ i, Skyview (g i)}
    {R : Arith} [R.Full] {P : PrimePlaces R} {r : Recipe U g κ} {t : ETape P crumb}
    {c : Cake r t} {b : I → Bins} {w : ℝ} {X : Crumb}
    {D : ∀ i, Score2 (r.dCut X i)}
    (h : c.Valid b) (hw : X.mass < w) (hd : Bins.Approx U D)
    (hs : ∀ z, ∃ d : ∀ i, (g i).S.Cut (r.label i),
      ∀ᶠ i in U.f, (D i).ge z = (r.dStage X i).st (d i)) :
    (c.dry w X).Ready ((c.dry w X).vel D) := by
  apply (h.dry hw).ready_levels hd
  intro z
  obtain ⟨d,hz⟩ := hs z
  rw [(h.dry hw).congr hz]
  obtain ⟨k,hk⟩ := h.plinth d
  exact (hk.dry hw).imp fun _ => And.left

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
