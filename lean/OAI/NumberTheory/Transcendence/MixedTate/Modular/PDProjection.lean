module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.RelativeQuotient
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.OpenQuotient
public import OAI.NumberTheory.Transcendence.Geo.PD.SupportGauge
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Modular duality projection

Via Poincaré pairing desired modular projection from open-curve
cohomology, compatible with jumps and Hodge structures. Diamond
invariance.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
open MumfordTate Cell Betti Groups _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular Zeta

variable {M : ℕ} (S : CurveModel M)
local notation "qc" => algebraMap ℚ ℂ

abbrev pairing : Hs S.Y 1 →ₗ[ℂ] S.H →ₗ[ℂ] ℂ :=
  dualPairB Qc ℂ S.bd S.inc 1 (by decide)

variable {I J : Type} [Fintype I] [Fintype J]
  (r : S.pairCell.Frames qc 1 I) (s : (single S.Y).Frames qc 1 J)

attribute [local irreducible] Cell.coh Cx.Hom.H

section
/-- Matrix to the dual of relative cohomology. -/
def pdMat : Matrix I J ℂ :=
  .of (fun i j => S.pairing (s.bc j) (r.bc i))

omit [Fintype I] in
lemma pdMat_mulVec (x) (i) :
    (S.pdMat r s *ᵥ x) i = S.pairing (s.B x) (r.bc i) := by
  rw [Frames.B_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rfl

lemma pdMat_apply (x y) :
    y ⬝ᵥ (S.pdMat r s *ᵥ x) = S.pairing (s.B x) (r.B y) := by
  rw [Frames.B_apply r, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, pdMat_mulVec]; rfl

variable [AnRegular] [Poincare]

omit [Fintype I] [Fintype J] in
lemma pdMat_rat : IsRationalPoint ℚ (S.pdMat r s) := by
  intro σ hσ
  refine Matrix.ext fun i j => ?_
  change σ (S.pairing _ _) = S.pairing _ _
  unfold pairing Frames.bc
  rw [dualPairB_castB _ _ S.pdPair]
  apply hσ

variable [HBFinite] [KunB]

lemma pdMat_surj : Function.Surjective (S.pdMat r s).mulVec := by
  intro v
  classical
  have e : Function.Surjective S.pairing :=
    (isInverse_dualPairB Qc ℂ S.pdPair _).bijective_left.surjective
  obtain ⟨z,hz⟩ := e (r.bcBasis.constr ℂ v)
  obtain ⟨x,rfl⟩ := s.bijective_B.surjective z
  exact ⟨x, funext fun i => by rw [pdMat_mulVec,hz, ← r.bcBasis_apply]; simp⟩

variable [DecidableEq I] [DecidableEq J]

omit [KunB] [AnRegular] [Poincare] in
private lemma frameGauge {X : Cell (SchFT ℚ)} (r : X.Frames qc 1 I)
    (g : Gauge qc) (v) :
    r.B ((g.gl X 1 r.b).val *ᵥ v) = g.actB X 1 (r.B v) := by
  obtain ⟨y,rfl⟩ := r.bcBasis.equivFun.surjective v
  rw [Frames.B_eq,Frames.B_eq,LinearEquiv.symm_apply_apply]
  apply r.bcBasis.equivFun.eq_symm_apply.mpr _ |>.symm
  rw [Gauge.val_gl, ← BaseGauge.matrix_actB]
  exact (LinearMap.toMatrix_mulVec_repr r.bcBasis r.bcBasis (g.actB X 1) y).symm

lemma pdMat_isHom :
    (((single S.Y).gsys qc 1 s.b).tateTwist (GSys.tate _) 1).IsHom
      (S.pairCell.gsys qc 1 r.b).dual (S.pdMat r s) := by
  refine GSys.isHom_iff.mpr ⟨S.pdMat_rat r s, fun g => ?_⟩
  rw [RSys.tateTwist_T, RSys.dual_T, Cell.gsys_T, Cell.gsys_T]
  apply ext_of_mulVec_single
  intro x
  have ext {a b : I → ℂ} (h : ∀ y, y ⬝ᵥ a = y ⬝ᵥ b) : a = b := funext fun i => by
    simpa using h (Pi.single i 1)
  refine ext fun y => ?_
  obtain ⟨z,rfl⟩ := msurj_gl (g.gl _ _ r.b) y
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  conv_rhs => rw [glDual_val, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    Units.inv_mul, one_mulVec]
  rw [gl_smul_val, smul_mulVec, mulVec_smul, dotProduct_smul, zpow_one,
    pdMat_apply, pdMat_apply, frameGauge, frameGauge]
  rw [pairing, BaseGauge.dualPairB_actB (Gauge.chi_ne_zero g) S.pdPair, pow_one,
    smul_eq_mul, GSys.tate_gl1, inv_mul_cancel_left₀ g.chi_ne_zero]

omit [HBFinite] in
lemma pdMat_hom [ArchTateTheory] (m : ℕ) :
    ((s.arch ⊥).tateTwist (archTate _) (m+2)).IsHom
      (S.relDual r m) (S.pdMat r s) := by
  have h := (S.pdMat_isHom r s).of_reads
    ((s.reads_arch (K := ⊥) .rat).tateTwist (reads_archTate .rat) _)
    (r.reads_arch .rat).dual
  have k := h.tateTwist (archTate _) (m+1)
  rwa [← RSys.tateTwist_add, show (1 + (m+1 : ℤ)) = m+2 by omega] at k

end

/-! ### Naturality of relative forms -/

open Analytic Form

section

open Cx.fiber

variable {X D Y E : Type} [TopologicalSpace X] [TopologicalSpace D]
  [TopologicalSpace Y] [TopologicalSpace E] [Plots X] [Plots D] [Plots Y] [Plots E]
  {i : ℤ}

lemma relPullIntegral {b : C(D,X)} {hb : ∀ x, SmoothAt b x}
    {α : Form X} {β : Form D} (ha : d α = 0)
    (hp : pullGlobal b hb α = d β) {z : relCohom ℂ b i}
    (e : (relRestrictSmooth ℂ b hb).H i z = relIntegralClass b hb i α β)
    (c : C(E,Y)) (hc : ∀ x, SmoothAt c x)
    (f : C(Y,X)) (hf : ∀ x, SmoothAt f x)
    (g : C(E,D)) (hg : ∀ x, SmoothAt g x) (w : f.comp c = b.comp g) :
    (relRestrictSmooth ℂ c hc).H i (relPullH ℂ c b f g w i z) =
      relIntegralClass c hc i (pullGlobal f hf α) (pullGlobal g hg β) := by
  obtain ⟨u,hu,rfl,hx,hy⟩ := exists_relIntegral_rep ha hp e
  rw [relPullH_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    Cx.Hom.H_cl _ hu, relIntegralClass]
  refine congrArg _ (Cx.fiber.ext ?_ ?_)
  · change ((restrictSmooth ℂ Y).comp (Betti.pull ℂ f)).f i (Cx.fiber.fst u) =
      integralCochain i (pullGlobal f hf α)
    rw [restrictSmooth_pull ℂ f hf, Cx.Hom.comp_f, AddMonoidHom.comp_apply, hx,
      smoothPull_integralCochain]
  · change ((restrictSmooth ℂ E).comp (Betti.pull ℂ g)).f (i-1) (Cx.fiber.snd u) =
      integralCochain (i-1) (pullGlobal g hg β)
    rw [restrictSmooth_pull ℂ g hg, Cx.Hom.comp_f, AddMonoidHom.comp_apply, hy,
      smoothPull_integralCochain]

end

open CongruenceSubgroup

variable [AnRegular] [Poincare]

lemma pairing_diamond (g : Gamma0 M) (f : Forms M)
    (hg : SlashAction.map (2:ℤ) g.val (⇑f) = ⇑f) (x : Hs S.Y 1) :
    S.pairing (sp (S.diamondY g) x) (S.cuspClass f) = S.pairing x (S.cuspClass f) := by
  obtain ⟨δ,hδ⟩ := S.exists_diamondBD g
  let b := S.bd.an Qc
  let hb := Geo.smoothAtAn Qc S.bd
  let a := (S.diamondX g).an Qc
  have w : a.comp b = b.comp (δ.an Qc) := by
    ext t : 1
    change (S.diamondX g).pt (S.bd.pt t) = S.bd.pt (δ.pt t)
    rw [← SFT.pt_comp, ← hδ, SFT.pt_comp]
  let p := pairB Qc ℂ 1 S.bd
  have hread :
      (relRestrictSmooth ℂ b hb).H 1 (p (S.cuspClass f)) =
        relIntegralClass b hb 1 (S.df f) 0 :=
    S.read_cuspClass f
  have e :
      relPullH ℂ b b a _ w 1 (p (S.cuspClass f)) = p (S.cuspClass f) := by
    have hi : Function.Injective ((relRestrictSmooth ℂ b hb).H 1) := by
      intro y z eq
      obtain ⟨y,rfl⟩ := p.surjective y
      obtain ⟨z,rfl⟩ := p.surjective z
      exact congrArg p (S.bijective_readSmooth.injective eq)
    apply hi
    rw [relPullIntegral (S.df_closed f) (S.pull_bd (S.df_deg f)) hread b hb a
      (Geo.smoothAtAn _ _) _ (Geo.smoothAtAn _ δ), hread, map_zero]
    exact congrArg (fun z => relIntegralClass b hb 1 z 0) (S.df_diamond f g hg _)

  let t := (S.diamondY g).an Qc
  let u := (S.diamondY g⁻¹).an Qc
  have hl : Function.LeftInverse u t := S.diamondY_cancel g
  have hr : Function.RightInverse u t := by
    simpa only [inv_inv] using! S.diamondY_cancel g⁻¹
  have cp := S.pdPair.compactPair Qc
  calc
    _ = dualPair b (S.inc.an Qc) 1 (by decide) (plain (sp (S.diamondY g) x))
        (relPullH ℂ b b a _ w 1 (p (S.cuspClass f))) := by rw [e]; rfl
    _ = _ := by
      rw [plain_sp]
      refine cp.dualPair_relPullH _ cp _ _ _ t ?_ ⟨hl.injective,hr.surjective⟩ ?_ _ _
      · ext y : 1
        change (S.diamondX g).pt (S.inc.pt y) = S.inc.pt ((S.diamondY g).pt y)
        rw [← SFT.pt_comp, ← diamond_inc, SFT.pt_comp]
      · intro y
        exact ⟨(((SFT.anPlotFunctor Qc).map (S.diamondY g)).regAt _), u,
          (((SFT.anPlotFunctor Qc).map (S.diamondY g⁻¹)).regAt _), Filter.Eventually.of_forall hl,
          Filter.Eventually.of_forall hr⟩

/-! ### Composite projection -/

namespace RelativeQuotient

variable [DecidableEq I] [Geo.Mixed] {O : Orbit} {m : ℕ} {S r}
  (q : S.RelativeQuotient r O m)

def proj : Hs S.Y 1 →ₗ[ℂ] (O.Ax → ℂ) :=
  q.p.mulVecLin ∘ₗ LinearMap.pi (fun i => S.pairing.flip (r.bc i))

def pi : Matrix O.Ax J ℂ :=
  q.p * S.pdMat r s

omit [AnRegular] [Poincare] in
lemma proj_B (v) : q.proj (s.B v) = q.pi s *ᵥ v := by
  rw [pi, ← mulVec_mulVec, funext (S.pdMat_mulVec r s v)]
  rfl

lemma proj_rat {x} (h : RatH x) : IsRationalPoint ℚ (q.proj x) := by
  intro σ hσ
  change twist σ (q.p *ᵥ (fun i => S.pairing x (r.bc i))) =
    q.p *ᵥ (fun i => S.pairing x (r.bc i))
  rw [twist_matrix_mulVec,q.hom.rat σ hσ]
  refine congrArg (q.p.mulVec) (funext fun i => ?_)
  change σ (S.pairing x _) = S.pairing x _
  obtain ⟨x,rfl⟩ := h
  rw [pairing,Frames.bc, dualPairB_castB _ _ S.pdPair]
  apply hσ

omit [AnRegular] [Poincare] in
lemma proj_test (x) (f : O) :
    (q.W.test *ᵥ q.proj x) f =
      S.pairing x (S.cuspClass (raiseForm M f.val)) := by
  change q.W.test f ⬝ᵥ (q.p *ᵥ (fun i => S.pairing x (r.bc i))) = _
  rw [dotProduct_mulVec, show q.W.test f ᵥ* q.p = _ from q.test f,
    ← S.B_cuspVec r, Frames.B_apply,map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul]; rfl

include s in
lemma proj_diamond (h : O.level ∣ M) (g : Gamma0 M) (hg : g.val ∈ Gamma1 O.level)
    (x) : q.proj (sp (S.diamondY g) x) = q.proj x := by
  obtain ⟨y,rfl⟩ := s.bijective_B.surjective x
  rw [Frames.B_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,map_smul]
  have hr : RatH (s.bc j) := ⟨_,rfl⟩
  refine congrArg _ (q.W.detect_rat (q.proj_rat (hr.pull _)) (q.proj_rat hr)
    (funext fun f => ?_))
  rw [proj_test,proj_test]
  refine S.pairing_diamond _ _ ?_ _
  rw [coe_raiseForm ((Orbit.level_eq f).symm ▸ h)]
  exact invAt f.val.form _ ((Orbit.level_eq f).symm ▸ hg)

variable [KunB]

lemma pi_surj : Function.Surjective (q.pi s).mulVec := by
  intro x
  obtain ⟨y,-,hy⟩ := q.lift x
  obtain ⟨z,rfl⟩ := S.pdMat_surj r s y
  exact ⟨z,(mulVec_mulVec ..).symm.trans hy⟩

lemma pi_hom [DecidableEq J] [ArchTateTheory] :
    ((s.arch ⊥).tateTwist (archTate _) (m+2)).IsHom q.V (q.pi s) :=
  q.hom.comp (S.pdMat_hom r s m)

end RelativeQuotient
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
