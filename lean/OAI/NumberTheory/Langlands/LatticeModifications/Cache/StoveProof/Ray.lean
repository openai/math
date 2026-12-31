module

public import OAI.NumberTheory.Langlands.Probe.High
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Ranked.Rank
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
# From smoke to a piano ray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof

open DG _root_.CategoryTheory Lab Filter

variable {ι : Type} {S : Test ι} {d : ℕ}
  {R A : DGCat.{0}} [Stable A]

-- A stable property of evaluations propagates from high packet
-- widths to a complete ray of probes.
def beam (h : ι → ℚ) : Stencil Unit ι := ⟨0,fun _ => h⟩

lemma beam_label (h : ι → ℚ) (x) : (beam h).label x = x () • h := by
  rw [Stencil.label, ← Euler.map_axis_expansion, Fintype.sum_unique, Stencil.mat_axis]
  exact zero_add _

lemma beam_route {h : ι → ℚ} (hh : S.cone.Pos (qr h)) {w} (hw : w ∈ Probe.upper) :
    (beam h).route w ∈ S.cone.tube := by
  rw [mem_tube,Stencil.im_route, ← Euler.map_axis_expansion, Fintype.sum_unique,
    rx_axis, Stencil.mat_axis]
  exact hh.smul (hw ())

variable [RoofLaw] {h : ι → ℚ}

lemma beam_all (r : S.Rich d) {g} (p : S.Pencil g (beam h))
    {P : Enh R A → Prop} (hp : (R ⇉ A).triCat.Stable P)
    (F : Enh R (S.Rep A))
    (smoke : ∀ᶠ t : ℚ in atTop, ∃ x, S.rank x = 1 ∧ S.label x = t • h ∧
      P ((S.atPacket A x).enh.comp F)) (i : (Probe.shape ℚ g).Obj) :
    P ((vert A i).enh.comp ((p.arm.pre A).enh.comp F)) := by
  obtain ⟨c,hc⟩ := eventually_atTop.mp smoke
  refine Probe.eval_of_high_ray hp _ c ?_ i
  intro x hx
  obtain ⟨a,ha,la,pa⟩ := hc _ hx
  obtain ⟨b,hb,lb,⟨e⟩⟩ := p.staged x
  obtain ⟨f⟩ := r.toRanked.iso (la.trans ((beam_label h x).symm.trans lb.symm)) (ha.trans hb.symm)
  let G : Enh S.T (R ⇉ A) := (swapDiag R.bar S.T.bar A).obj F

  have eq (v : S.T.Obj) : (vert A (K := S.T.bar) v).enh.comp F = G.ob v := by
    rw [Strict.enh_comp]
    exact congrArg (fun q => Strict.obj q F) (vert_swap _ _ _ v).symm
  rw [Test.atPacket,eq] at pa
  rw [← DGCat.Obj.comp_assoc,← Strict.comp_enh,DGCat.Obj.pre,Shape.Hom.vert_pull,eq]
  exact hp.via_iso (G.h.mapIso (f ≪≫ e.symm)) pa

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof
