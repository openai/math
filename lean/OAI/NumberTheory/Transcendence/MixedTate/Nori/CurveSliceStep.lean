module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveSlice
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Affine.Ambient
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkAffine
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-! # Marked curve slicing by weak Lefschetz -/

public section

open Function AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.CurveSlice

open SFT Cell

variable {A X : SchFT qbar}

private lemma lift_marker (p : A ⟶ X) (surj : Surjective (p.an qfiber))
    (x : base (Sp qbar) ⟶ X) :
    ∃ a, a ≫ p = x := by
  obtain ⟨x,rfl⟩ := X.sectionEquiv.surjective x
  obtain ⟨z,hz⟩ := surj ((X.sectionEquiv x).pt (basePt qfiber))
  have h : x ∈ Set.range p.pt := by
    rw [p.ratPt_mem_range]
    refine ⟨z.val.support, ?_⟩
    have h := congrArg (fun y => y.val.support) hz
    simp only [section_eval_val, Scheme.pt.support_map] at h
    exact h
  obtain ⟨a,rfl⟩ := h
  exact ⟨A.sectionEquiv a,rfl⟩

private lemma inj_pullB (p : A ⟶ X)
    (h : Injective (Betti.pullH ℚ (p.an qfiber) 1)) :
    Injective (pullB qfiber ℚ 1 (singleMap p)) := by
  intro x y e
  apply (singleB qfiber ℚ 1 X).injective
  apply h
  rw [← singleB_pullB, ← singleB_pullB, e]

theorem assemblyStep [QConnectivity] (jou : TopAffine.WeakJouanolou)
    (slice : WeakLefschetz.Slice) : CurveSlice where
  slice {X} good {I} _ d := by
    have := good.qp; have := good.smooth; have := good.conn
    obtain ⟨A,p,σ,hp,hA,hconn,hσ⟩ := jou (algebraMap qbar ℂ) X
    have := p.smooth_π
    choose a ha using fun i => lift_marker p (fun x => ⟨_, hσ x⟩) (d i)
    obtain ⟨b,binj,hb⟩ := markAffine a
    let L := A.prod (A1 qbar)
    have : IsAffine L.X := prod_isAffine ..
    have : PathConnectedSpace (L.pt qfiber) :=
      let e := ((prodPtHomeo A _ qfiber).trans ((Homeomorph.refl _).prodCongr
        (A1.anHomeomorph qfiber))).symm
      e.surjective.pathConnectedSpace e.continuous
    have := (QConnectivity.anal L).mpr inferInstance
    let z : L.X := Classical.ofNonempty
    let m := L.π.rdim z
    have hm : 1 ≤ m := by
      dsimp only [m, L]; rw [rdim_prod, A1.rdim_π]; omega
    obtain ⟨U,f,u,_,hu,sU,dU,aU,cU,iU⟩ := slice (algebraMap qbar ℂ) L m
      (fun x => L.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x z) b 1 one_pos hm
    refine ⟨U,u,f ≫ fst A (A1 qbar) ≫ p, ⟨sU,dU,cU⟩, aU, ?_, ?_, ?_⟩
    · intro i j e; apply binj; rw [← hu, ← hu, e]
    · intro i
      rw [← Category.assoc, hu, ← Category.assoc, hb, ha]
    · rw [pullB, singleMap_comp, pullS_comp, singleMap_comp, pullS_comp]
      refine (inj_pullB f (iU 1 (by norm_num))).comp
        ((bijective_pullB_affine _ _ _ _).1.comp (inj_pullB p ?_))
      have e : (p.an qfiber).comp σ = .id _ := ContinuousMap.ext hσ
      suffices h : LeftInverse (Betti.pullH ℚ σ 1) (Betti.pullH ℚ (p.an qfiber) 1) from h.injective
      intro x
      rw [← LinearMap.comp_apply, ← Betti.pullH_comp, e, Betti.pullH_id]
      rfl

end OAI.NumberTheory.Transcendence.MixedTate.CurveSlice
