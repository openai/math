module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacInputs
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.FullProbe
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.SemiDetector
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.HodgeToJac
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub

/-! # Separation and fullness by the Jacobian argument -/

open Function Module Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups Cell Jac

variable {n k m l : Type} [Fintype n] [Fintype m]
  {q : Matrix l n ℂ}

lemma ThreeStep.TriDiagram.surj_inc (D : ThreeStep.TriDiagram n m k) (qs : Surjective q.mulVec)
    (v) (norm : (D.bd *ᵥ v) () = 1) (ker : q *ᵥ v = 0) :
    Surjective (q * D.inc).mulVec := by
  intro y
  obtain ⟨x,rfl⟩ := qs y
  have eq : D.bd *ᵥ (x - (D.bd *ᵥ x) () • v) = 0 := by
    rw [mulVec_sub, mulVec_smul]
    funext i; cases i; simp [norm]
  obtain ⟨z,hz⟩ := (D.exact_inc _).mp eq
  exact ⟨z, by rw [← mulVec_mulVec, hz, mulVec_sub, mulVec_smul, ker, smul_zero, sub_zero]⟩


variable [NGaugeJumps] [NTateTheory] [KunB] [DiagPerfect] [Frames.Existence]
    [Theta.Polarized] [AGp.SemiLiftTheory] [AGp.ExpTheory] [AGp.GeometryTheory]
    [MumfordTate.ArchTheory] [JacInputs] [Realization] [JacSpecialization]

lemma separates (track : HTracks) : Separates qbarHodgeGauge := by
  intro a n _ _ r k _ _ Y q hq qs kill y ry detect
  have := a.target.qp
  obtain ⟨c,hlog⟩ := JacInputs.open_curve a.good a.pt
  let u := (single a.curve).frames qbarMap 1
  let b := (single c.X).frames qbarMap 1
  let D := curveTri r u c.j b
  have hc := (compatible_curve r u c.good b).restrict qbarHodgeGauge
  rw [track.tate] at hc
  have cs : Surjective D.cap.mulVec :=
    (LinearMap.surjective_toMatrixOver_mulVec ..).mpr
      (LinearMap.dualMap_surjective_of_injective c.good.injective_pull)
  have qi : Surjective (q * D.inc).mulVec := by
    refine D.surj_inc qs _ ?_ kill
    exact (bdMat_apply r a.vec).trans (by rw [a.norm, Rat.cast_one])
  obtain ⟨G,s,f,hF,hW,lat,ne⟩ := semi_detector hc.cap cs (track.compact c.good.compact b)
    hc.le (hq.comp hc.inc) qi _ (hq.rat.mulVec ry) detect
  let L := f.comp q.mulVecLin
  have : Nonempty ((SFT.markObj _ Bool).pt qfiber) := ⟨SFT.markPt qfiber _ true⟩
  have hr : IsRealized (toLie r L) := by
    refine Realization.semi c.good
      (lattice_toLie r L (fun _ v => lat _ (hq.rat.mulVec v)))
      (hodgeCondition_of_F r L (fun _ v => hF (hq.map_F_le _ _ ⟨_,v,rfl⟩)))
      (weightCondition_of_ker r L s c.j ?_) hlog
    intro x hx
    dsimp only [L, LinearMap.comp_apply, mulVecLin_apply]
    rw [← Basis.mulVec_toQVec u.b.dualBasis, mulVec_mulVec]
    apply hW
    change pushMat _ u b *ᵥ _ = _
    rw [pushMat, qmat, Basis.mulVec_toQVec, hx, map_zero]
  have := s.good.smooth
  have := s.qp
  obtain ⟨S,hS,e⟩ := stable_test r L hr
  refine ⟨S,hS,(e _ (r.b.dualBasis.isRational_toQVec _)).mpr ?_,fun hy => ne ((e _ ry).mp hy)⟩
  change f (q *ᵥ seed a r) = 0
  rw [kill, map_zero]

public theorem NOneFull.assemblyStep [JacIso] [CurveSlice] [CurveCaps] [QConnectivity]
    [QDimension] [TangentTheory] (track : HTracks) (av : AVGauge) : NOneFull :=
  full_of_separates track av (separates track)

end OAI.NumberTheory.Transcendence.MixedTate
