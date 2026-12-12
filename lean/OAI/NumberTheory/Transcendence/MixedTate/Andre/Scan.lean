module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Slice
public import OAI.NumberTheory.Transcendence.Geo.Point.Power
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Scanning powers

Take relative powers of the family, using reached markings to
identify fibers with a fixed torus. This varies continuously. A slice
gives an algebraic map realizing such a fiber.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti AGp Theta

section

variable {T : Scheme.{0}} {X : SFT T} {d : ℕ}

set_option backward.isDefEq.respectTransparency false in
lemma continuous_power {W : Type*} [TopologicalSpace W]
    (f : W → (X.power d).X.pt ℂ)
    (h : Continuous (fun w => (X.power d).π.pt (f w)))
    (hp : ∀ i, Continuous (fun w => (X.powerProj i).hom.pt (f w))) :
    Continuous f := by
  induction d with
  | zero =>
    change Continuous (fun w => Scheme.Hom.pt (𝟙 T) (f w)) at h
    simpa using! h
  | succ d ih =>
    refine (X.prod_pb (X.power d)).isEmbedding_pt.continuous_iff.mpr
      (Continuous.prodMk ?_ (ih _ ?_ ?_))
    · simpa only [SFT.powerProj_zero] using! hp 0
    · simpa only [← Scheme.pt.pt_comp, SFT.Hom.over] using! h
    · intro i
      simpa only [SFT.powerProj_succ, SFT.comp_hom, ← Scheme.pt.pt_comp] using! hp i.succ

def ptPower (X : SFT T) (t : T.pt ℂ) (d : ℕ) :
    (Fin d → X.pt t) ≃ₜ (X.power d).pt t where
  toFun := SFT.powerPt
  invFun x i := (X.powerProj i).an t x
  left_inv x := funext (SFT.powerPt_proj x)
  right_inv := SFT.powerPt_powerProj
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_power _ ?_ ?_)
    · exact continuous_const.congr (fun w => (SFT.powerPt w).property.symm)
    · intro i
      simpa [Function.comp_def] using continuous_subtype_val.comp (continuous_apply i)
  continuous_invFun := continuous_pi (fun i => ((X.powerProj i).an t).continuous)

variable {A : AGp T}

lemma power_projective (av : A.AbVar) : IsProjective (A.alg.power d).π :=
  SFT.power_property @IsProjective av.projective d

lemma power_smooth (av : A.AbVar) : Smooth (A.alg.power d).π := by
  have := av.smooth
  induction d with
  | zero => change Smooth (𝟙 T); infer_instance
  | succ d ih =>
    change Smooth (Limits.pullback.fst _ _ ≫ _)
    infer_instance

lemma power_connected [ConnectedSpace T] (av : A.AbVar) :
    ConnectedSpace (A.alg.power d).X := by
  have := av.smooth
  have := av.geo
  induction d with
  | zero => exact inferInstanceAs (ConnectedSpace T)
  | succ d ih =>
    change ConnectedSpace (Limits.pullback A.alg.π (A.alg.power d).π : Scheme)
    infer_instance

variable [ExpTheory] {n : Type} [Fintype n] {t : T.pt ℂ}

abbrev Model (n : Type) (d : ℕ) : Type := Fin d → Mark.Torus n

def tour (d : ℕ) (av : A.AbVar) (m : A.Mark t n) (hi : m.Integral) :
    Model n d ≃ₜ (A.alg.power d).pt t :=
  (Homeomorph.piCongrRight (fun _ => m.torusHomeo av hi)).trans
    (ptPower A.alg t d)

lemma tour_proj (av : A.AbVar) (m : A.Mark t n) (hi : m.Integral)
    (z : Model n d) (i : Fin d) :
    (A.alg.powerProj i).hom.pt (tour d av m hi z).val =
      (m.torusHomeo av hi (z i)).val :=
  SFT.powerPt_hom_proj (fun i => m.torusHomeo av hi (z i)) i

end

variable {S : SchFT qbar} {A : AGp S.X} {d : ℕ}

abbrev total (A : AGp S.X) (d : ℕ) : SchFT qbar :=
  (A.alg.power d).post S.π

lemma total_smooth [Smooth S.π] (av : A.AbVar) : Smooth (total A d).π := by
  have := power_smooth (d := d) av
  change Smooth (_ ≫ _)
  infer_instance

lemma total_qp [IsAffine S.X] (av : A.AbVar) : IsQuasiProjective (total A d).π := by
  have := IsQuasiProjective.of_affine S.π
  have := power_projective (d := d) av
  change IsQuasiProjective (_ ≫ _)
  have := IsProjective.isQuasiProjective (A.alg.power d).π
  infer_instance

lemma total_connected [Analytic.Connectivity] [ConnectedSpace (S.pt qc)]
    (av : A.AbVar) : ConnectedSpace (total A d).X :=
  have := (Analytic.Connectivity.conn_iff S qc).mp inferInstance
  power_connected av

def familyMap (A : AGp S.X) (d : ℕ) :
    C((total A d).pt qc, S.pt qc) :=
  SFT.Hom.an (X := total A d) (Y := S) ⟨(A.alg.power d).π, rfl⟩ qc

lemma familyMap_proper (av : A.AbVar) : IsProperMap (familyMap A d) :=
  have := power_projective (d := d) av
  have := IsProjective.isProper (A.alg.power d).π
  (A.alg.power d).π.isProperMap_an rfl

variable [ExpTheory] {n : Type} [Fintype n]

def stamp (d : ℕ) (av : A.AbVar) (x) (m : A.Mark (base S x) n) (hi : m.Integral) :
    C(Model n d, (total A d).pt qc) :=
  (atFiber (A.alg.power d) x).comp (tour d av m hi)

lemma stamp_joint (d : ℕ) (av : A.AbVar) (u : Mark.Patch A (base S) n) :
    Continuous (fun t : u.U × Model n d =>
      stamp d av _ (u.mark t.1) (u.integral _) t.2) := by
  let v (t : u.U × Model n d) := tour d av (u.mark t.1) (u.integral _) t.2
  refine continuous_induced_rng.mpr (continuous_power (fun t => (v t).val) ?_ ?_)
  · exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).congr
      (fun t => (v t).property.symm)
  · intro i
    simp only [v, tour_proj]
    exact (u.joint.torus av.toGood u.integral).comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

lemma stamp_fiber (av : A.AbVar) (x) (m : A.Mark (base S x) n) (hi : m.Integral) :
    Set.BijOn (stamp d av x m hi) Set.univ (familyMap A d ⁻¹' {x}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    exact Subtype.ext (tour d av m hi z).property
  · intro z _ z' _ h
    have e := congrArg Subtype.val h
    exact (tour d av m hi).injective (Subtype.ext e)
  · intro w hw
    change familyMap A d w = x at hw
    have h := congrArg Subtype.val hw
    obtain ⟨z, hz⟩ := (tour d av m hi).surjective ⟨w.val, h⟩
    have e := congrArg Subtype.val hz
    exact ⟨z, Set.mem_univ _, Subtype.ext e⟩

def scalePow (A : AGp S.X) (d : ℕ) (k : ℤ) : A.alg.power d ⟶ A.alg.power d :=
  SFT.powerMap (fun _ => (k • 𝟙 A).alg)

def scaleMap (A : AGp S.X) (d : ℕ) (k : ℤ) :
    C((total A d).pt qc, (total A d).pt qc) :=
  ((scalePow A d k).post S.π).an qc

omit [ExpTheory] in
lemma family_scale (k : ℤ) (z) : familyMap A d (scaleMap A d k z) = familyMap A d z := by
  apply Subtype.ext
  change (A.alg.power d).π.pt ((scalePow A d k).hom.pt z.val) = _
  rw [← Scheme.pt.pt_comp, SFT.Hom.over]
  rfl

lemma stamp_scale (k : ℤ) (av : A.AbVar) (x) (m : A.Mark (base S x) n) (hi : m.Integral)
    (z) :
    stamp d av x m hi (k • z) = scaleMap A d k (stamp d av x m hi z) := by
  refine congrArg (atFiber _ x)
    (show tour d av m hi (k • z) = (scalePow A d k).pt (tour d av m hi z) from ?_)
  have tor (z) : tour d av m hi z = SFT.powerPt (fun i => m.torusHomeo av hi (z i)) := rfl
  rw [tor, tor, scalePow, SFT.powerMap_powerPt]
  congr 1
  funext i
  rw [alg_pt, zsmul_pt, id_pt]
  exact map_zsmul (m.torus av.toGood hi) k (z i)

lemma stamp_change (av : A.AbVar) (x)
    {m m' : A.Mark (base S x) n}
    {hi : m.Integral} {hi' : m'.Integral} (δ : Mark.Torus n → Mark.Torus n)
    (h : ∀ z, m.torusHomeo av hi (δ z) = m'.torusHomeo av hi' z)
    (z : Model n d) :
    stamp d av x m hi (fun i => δ (z i)) = stamp d av x m' hi' z :=
  congrArg (atFiber _ x) (congrArg SFT.powerPt (funext (fun i => h (z i))))

namespace Slice

variable {av : A.AbVar} {x} {m : A.Mark (base S x) n} (a : Slice av m)

def fiberSP (a : Slice av m) (d : ℕ) : SP where
  alg := a.B.alg.power d
  smooth := power_smooth a.bv
  projective := power_projective a.bv
  connected := power_connected a.bv

lemma base_eq : a.u.pt qc = base S x := by
  let y := a.mark.torusHomeo a.bv a.hi 0
  have h := congrArg Subtype.val (DFunLike.congr_fun a.compat 0)
  change a.cart.hom.pt y.val = (m.torusHomeo av a.integral 0).val at h
  rw [← y.property, ← Scheme.pt.pt_comp, ← a.cart.pb.w, Scheme.pt.pt_comp, h]
  exact (m.torusHomeo av a.integral 0).property

def ticket (a : Slice av m) (d : ℕ) : Model n d ≃ₜ (a.fiberSP d).pt :=
  tour d a.bv a.mark a.hi

def view (a : Slice av m) (d : ℕ) : C(Model n d, (a.fiberSP d).pt) :=
  a.ticket d

def proj (a : Slice av m) (i : Fin d) : (a.fiberSP d).alg ⟶ (SP.av a.bv).alg :=
  a.B.alg.powerProj i

lemma proj_view (i : Fin d) (z) :
    (a.proj i).an qc (a.view d z) = a.mark.torusHomeo a.bv a.hi (z i) :=
  Subtype.ext (tour_proj ..)

lemma model (d : ℕ) :
    ∃ f : (a.fiberSP d).alg ⟶ total A d,
      (f.an qc).comp (a.view d) = stamp d av x m a.integral := by
  obtain ⟨f,hf,hp⟩ := SFT.power_exists_lift (A := A.alg)
    ((a.B.alg.power d).π ≫ a.u)
    (fun i : Fin d => (a.B.alg.powerProj i).hom ≫ a.cart.hom)
    (by intro i; rw [Category.assoc, a.cart.pb.w, ← Category.assoc, SFT.Hom.over])
  have ho : f ≫ (total A d).π = (a.fiberSP d).alg.π := by
    change f ≫ ((A.alg.power d).π ≫ S.π) = (a.B.alg.power d).π
    rw [← Category.assoc, hf, Category.assoc, a.hu, Category.comp_id]
  refine ⟨⟨f,ho⟩, ContinuousMap.ext (fun z => Subtype.ext ?_)⟩
  change f.pt (tour d a.bv a.mark a.hi z).val = (tour d av m a.integral z).val
  apply SFT.power_pt_hom_ext
  · rw [← Scheme.pt.pt_comp, hf, Scheme.pt.pt_comp,
      (tour d a.bv a.mark a.hi z).property, a.base_eq, (tour d av m a.integral z).property]
  · intro i
    rw [← Scheme.pt.pt_comp, hp, Scheme.pt.pt_comp, tour_proj, tour_proj]
    have h := congrArg Subtype.val (DFunLike.congr_fun a.compat (z i))
    exact h

end Slice

end OAI.NumberTheory.Transcendence.MixedTate.Andre
