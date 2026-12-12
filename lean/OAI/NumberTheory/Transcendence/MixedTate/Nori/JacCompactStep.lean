module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacCompact
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacInputs
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.HodgeToJac
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.AVType
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.MixedTate.AV.CommonAffine
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPath

/-! # Quotients of compact Jacobians -/

noncomputable section
open Function Module Matrix AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups Cell

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k] {X : SchFT qbar}

abbrev inc (x : sections X) := inCone (singleMap x)

lemma bijective_inc (x : sections X) : Bijective (pushOne (inc x)) := by
  have h : Bijective (forgetB qfiber ℚ 1 x) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_, surjective_forgetB _ _ _ one_ne_zero⟩
    intro u hu
    obtain ⟨v,rfl⟩ := (exact_δS_pullS _ _ (singleMap x) (zero_add 1) _).mp hu
    apply (exact_pullS_δS ..).mpr
    refine ⟨pullB qfiber ℚ 0 (singleMap X.toBase) v, ?_⟩
    rw [pullB, ← pullS_comp_apply, ← singleMap_comp,
      show x ≫ X.toBase = 𝟙 _ from by ext; simp, singleMap_id, pullS_id]
    rfl
  exact (LinearEquiv.ofBijective _ h).dualMap.bijective

lemma translate (A : AGp (Sp qbar)) (p : sections A.alg) :
    ∃ e : A.alg ≅ A.alg, p ≫ e.hom = A.zeroHom := by
  let a : A.ratPt := A.run p (SFT.basePt _)
  refine ⟨asIso (A.ratTranslation (-a)), ?_⟩
  apply A.alg.sectionEquiv.symm.injective
  rw [SFT.sectionEquiv_symm, SFT.sectionEquiv_symm]
  change A.act A (A.ratTranslation (-a)) _ a = A.run A.zeroHom (SFT.basePt _)
  rw [AGp.run_zeroHom, AGp.act_ratTranslation, AGp.ratMap_id, add_neg_cancel]


lemma push_iso {Y : SchFT qbar} (e : X ≅ Y) :
    Bijective (pushOne (singleMap e.hom)) :=
  (pullBIso qfiber ℚ 1 (singleIso e)).dualMap.bijective

lemma unpoint (x : sections X)
    (A : AGp (Sp qbar)) (p : sections A.alg) (f : X ⟶ A.alg)
    (w : (SFT.base _).toBase ≫ p = x ≫ f)
    (sur : Surjective (pushOne (pairMap x p _ _ w))) :
    ∃ g : X ⟶ A.alg, x ≫ g = A.zeroHom ∧ Surjective (pushOne (singleMap g)) ∧
      ∀ v, pushOne (singleMap g) v = 0 ↔ pushOne (pairMap x p _ _ w) (pushOne (inc x) v) = 0 := by
  obtain ⟨e,he⟩ := translate A p
  have sq (v) : pushOne (inc p) (pushOne (singleMap f) v) =
      pushOne (pairMap x p _ _ w) (pushOne (inc x) v) := by
    ext; exact congrArg v (forgetB_pairMap _ _ _ w _).symm
  refine ⟨f ≫ e.hom, ?_, fun y => ?_, fun v => ?_⟩
  · rw [← Category.assoc, ← w, Category.assoc, he,
      show (SFT.base _).toBase = 𝟙 _ from rfl, Category.id_comp]
  · obtain ⟨y,rfl⟩ := (push_iso e).2 y
    obtain ⟨z,hz⟩ := sur (pushOne (inc p) y)
    obtain ⟨v,rfl⟩ := (bijective_inc x).2 z
    exact ⟨v, by rw [singleMap_comp, pushOne_comp, (bijective_inc p).1 ((sq _).trans hz)]⟩
  · rw [singleMap_comp, pushOne_comp, map_eq_zero_iff _ (push_iso e).1, ← sq,
      map_eq_zero_iff _ (bijective_inc p).1]

open Jac

variable {G : AGp (Sp ℂ)}

omit [DecidableEq k] in
lemma period_lattice (μ : G.Mark cfiber k) {v : k → ℂ} (h : IsRationalPoint ℚ v) :
    μ.period v ∈ G.latticeQ cfiber ∧ (μ.period v = 0 ↔ v = 0) := by
  refine ⟨?_, ⟨?_, by rintro rfl; rw [map_zero]⟩⟩
  · obtain ⟨u,rfl⟩ := isRationalPoint_vec_iff.mp h
    change μ.period (fun i => (u i : ℂ)) ∈ _
    rw [μ.period_rat]
    exact (μ.rat u).prop
  · obtain ⟨u,rfl⟩ := isRationalPoint_vec_iff.mp h
    change μ.period (fun i => (u i : ℂ)) = 0 → _
    rw [μ.period_rat]
    intro hu
    rw [μ.rat.map_eq_zero_iff.mp (Subtype.ext hu), map_zero]


variable {Y : HSys k} {x : sections X}

lemma onto_lattice (b : ROne (pair x) m) (μ : G.Mark cfiber k)
    {p : Matrix k m ℂ} (hp : IsRationalPoint ℚ p) (ps : Surjective p.mulVec) :
    G.latticeQ cfiber ≤ (toLie b (μ.period.comp p.mulVecLin)).range := by
  obtain ⟨i,hi,e⟩ := hp.exists_rightInverse ps
  intro y hy
  obtain ⟨u,hu⟩ := μ.rat.surjective ⟨y,hy⟩
  obtain ⟨z,hz⟩ := b.b.dualBasis.exists_toQVec (hi.mulVec (isRationalPoint_vecMap u))
  obtain ⟨w,rfl⟩ := (hpair x).surjective z
  refine ⟨w, ?_⟩
  change μ.period (p *ᵥ b.b.dualBasis.toQVec (hpair x w)) = _
  rw [hz, mulVec_mulVec, e, one_mulVec]
  exact (μ.period_rat u).trans (congrArg Subtype.val hu)

variable [Theta.Polarized] [Realization] [JacInputs] [JacSpecialization] [QConnectivity]
    [MumfordTate.ArchTheory] [AGp.ExpTheory]


lemma compact_pointed (h : IsCompactCurve X) (b : ROne (pair x) m)
    {p : Matrix k m ℂ} (av : AVType Y)
    (hp : (HOne qbarHodgeGauge b).IsHom Y p) (ps : Surjective p.mulVec) :
    ∃ (A : AGp (Sp qbar)) (f : X ⟶ A.alg),
      A.AbVar ∧ x ≫ f = A.zeroHom ∧ Surjective (pushOne (singleMap f)) ∧
      ∀ v, pushOne (singleMap f) v = 0 ↔
        p *ᵥ b.b.dualBasis.toQVec (pushOne (inc x) v) = 0 := by
  obtain ⟨G,μ,hG,hF⟩ := av.uniformize
  have := hG.smooth
  have := hG.projective
  have := IsProjective.isQuasiProjective G.alg.π
  have : Nonempty ((SFT.base _).pt qfiber) := ⟨SFT.basePt _⟩
  have := good_base.smooth
  obtain ⟨A,r,g,w,kg,gs,sm,pc,pj⟩ := qbar_realization b (μ.period.comp p.mulVecLin)
    (Realization.compact h hG
      (lattice_toLie _ _ fun _ hv => (period_lattice μ (hp.rat.mulVec hv)).1)
      (hodgeCondition_of_F _ _ fun _ hv => hF (hp.map_F_le _ _ ⟨_,hv,rfl⟩))
      (JacInputs.compact h x))
  obtain ⟨f,hf,fs,kf⟩ := unpoint x A r g w (gs (onto_lattice _ μ hp.rat ps))
  refine ⟨A,f,⟨⟨sm,?_⟩, pj hG.projective⟩,hf,fs,?_⟩
  · rw [← QConnectivity.geo, QConnectivity.anal]
    exact pc (hG.toGood.pathConnected cfiber)
  · intro v
    rw [kf, kg]
    exact (period_lattice μ (hp.rat.mulVec (b.b.dualBasis.isRational_toQVec _))).2

lemma compact_single [NGaugeJumps] [Frames.Existence]
    (h : IsCompactCurve X) (x : sections X) (r : ROne (single X) n)
    {q : Matrix k n ℂ} (av : AVType Y)
    (hq : (HOne qbarHodgeGauge r).IsHom Y q) (qs : Surjective q.mulVec) :
    ∃ (A : AGp (Sp qbar)) (f : X ⟶ A.alg),
      A.AbVar ∧ x ≫ f = A.zeroHom ∧ Surjective (pushOne (singleMap f)) ∧
      ∀ v, pushOne (singleMap f) v = 0 ↔ q *ᵥ r.b.dualBasis.toQVec v = 0 := by
  let b := (pair x).frames qbarMap 1
  let i := LinearMap.toMatrixOver (algebraMap ℚ ℂ) r.b.dualBasis b.b.dualBasis (pushOne (inc x))
  have bij : Bijective i.mulVec :=
    (LinearMap.bijective_toMatrixOver_mulVec ..).mpr (bijective_inc x)
  have ki : i.mulVecLin.ker = ⊥ := LinearMap.ker_eq_bot.mpr bij.1
  obtain ⟨p,hp,rfl⟩ := ((isHom_pushOne (inc x) r b).restrict le_rfl qbarHodgeGauge).desc
    bij.2 hq (ki.trans_le bot_le)
  obtain ⟨A,f,hA,hf,fs,kf⟩ := compact_pointed h b av hp (msurj_of_mul qs)
  exact ⟨A,f,hA,hf,fs,fun v => by rw [kf, ← mulVec_mulVec, Basis.mulVec_toQVec]⟩


public theorem JacCompact.assemblyStep [NGaugeJumps] [Frames.Existence]
    (track : HTracks) : JacCompact where
  exists_quotient h x _ _ _ r U hu := by
    rw [← r.hodge_dual_nsys] at hu
    obtain ⟨_,Y,q,hq,qs,rfl⟩ := hu.exists_epi
    obtain ⟨A,f,av,hf,fs,kf⟩ := compact_single h x r
      ((track.compact h r).subquotient (.of_epi hq qs)) hq qs
    refine ⟨A,f,av,hf,LinearMap.dualMap_surjective_iff.mp fs, fun b => ?_⟩
    let p := LinearMap.toMatrixOver (algebraMap ℚ ℂ) r.b.dualBasis b.dualBasis
      (pushOne (singleMap f))
    have rat : IsRationalPoint ℚ p := GSys.rational_map _
    have e (v) (hv : IsRationalPoint ℚ v) :
        v ∈ p.mulVecLin.ker ↔ v ∈ q.mulVecLin.ker := by
      obtain ⟨u,rfl⟩ := r.b.dualBasis.exists_toQVec hv
      rw [LinearMap.mem_ker, mulVecLin_apply, Basis.mulVec_toQVec,
        map_eq_zero_iff _ b.dualBasis.injective_toQVec]
      exact kf u
    rw [pullMat, ← Basis.toMatrixOver_dualMap]
    exact le_antisymm
      (rat.definedOver_ker.le_of_rat (fun v h r => (e v r).mp h))
      (hu.defined.le_of_rat (fun v h r => (e v r).mpr h))

end OAI.NumberTheory.Transcendence.MixedTate

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups Cell

public theorem JacIso.assemblyStep [JacCompact] [Frames.Existence] : JacIso where
  jac {X} h := by
    have := h.projective
    have good : GoodTarget X := ⟨h.smooth, IsProjective.isQuasiProjective _, h.conn⟩
    obtain ⟨x⟩ := good.point
    obtain ⟨A,f,av,_,inj,kf⟩ := JacCompact.exists_quotient h x (frames ..) (RSys.isSub_bot _)
    refine ⟨A,av,f,inj,LinearMap.dualMap_injective_iff.mp ?_⟩
    specialize kf ((single A.alg).frames qbarMap 1).b
    rw [pullMat, ← Basis.toMatrixOver_dualMap, LinearMap.ker_eq_bot] at kf
    exact (LinearMap.injective_toMatrixOver_mulVec ..).mp kf

end OAI.NumberTheory.Transcendence.MixedTate
