module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspArch
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PacketQuotient
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.CompactQuotient
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Stable

/-!
# Modular homology as quotient

The twisted dual of relative curve cohomology surjects onto
newform planes with their period-lattice data.
-/

@[expose] public section
noncomputable section

open Matrix CongruenceSubgroup

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
open Groups _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular MumfordTate Geo

theorem archTate_conj (K) : gl1 ((archTate K).jump conjGal) = -1 := by
  rw [RSys.jump, map_mul, map_inv, ← twist_gl1, gl1_archTate_P]
  rw [inv_mul_eq_iff_eq_mul]
  apply Units.ext
  change Complex.conjAe tau = tau * (-1)
  simp [tau,mul_neg,map_ofNat]

private def sgn (m : ℕ) : ℂ := (-1)^(m+1)

private lemma sgn_twice (m : ℕ) : sgn m * sgn m = 1 := by
  rw [sgn, ← mul_pow]; simp

variable {I : Type} [Fintype I] [DecidableEq I]

section
variable (X : RSys ⊥ HT I) (m : ℕ)

private lemma dual_T_vec (t : HT) (i j : ℤ × ℤ) (h : j + i = (-(m+1 : ℤ), -(m+1 : ℤ)))
    {v : I → ℂ} (hv : (X.T t).val *ᵥ v = hodgeChar i t • v) :
    v ᵥ* ((X.dual.tateTwist (archTate _) (m+1)).T t).val = hodgeChar j t • v := by
  rw [RSys.tateTwist_T, RSys.dual_T, gl1_archTate_T,gl_smul_val,glDual_val,vecMul_smul,
    vecMul_transpose]
  apply minj_gl (X.T t)
  rw [mulVec_smul,mulVec_mulVec,Units.mul_inv,one_mulVec,mulVec_smul,hv,smul_smul,
    ← hodgeChar_add,h,hodgeChar_apply,Units.val_zpow_eq_zpow_val,Units.val_inv_eq_inv_val,
    Units.val_mul, ← mul_zpow, _root_.zpow_neg, _root_.inv_zpow]

private lemma dual_c_vec {v w : I → ℂ} (h : (X.jump conjGal).val *ᵥ w = v) :
    v ᵥ* ((X.dual.tateTwist (archTate _) (m+1)).jump conjGal).val = sgn m • w := by
  rw [RSys.tateTwist_jump, RSys.dual_jump,gl_smul_val,glDual_val,vecMul_smul,vecMul_transpose,
    ← h,mulVec_mulVec,Units.inv_mul,one_mulVec, archTate_conj, Units.val_zpow_eq_zpow_val]
  simp [sgn, zpow_add₀, pow_succ]

private lemma dual_dR_vec (v : I → ℂ) :
    tau^(m+1) • v ᵥ* ((X.dual.tateTwist (archTate _) (m+1)).P⁻¹).val =
      X.P.val *ᵥ v := by
  rw [RSys.tateTwist_P, RSys.dual_P, gl_smul_inv, gl1_archTate_P,
    ← map_inv, gl_smul_val,glDual_val,inv_inv,vecMul_smul,vecMul_transpose,
    smul_smul,Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
  rw [← zpow_natCast, Nat.cast_add,Nat.cast_one,
    show tatePeriodUnit.val = tau from rfl, mul_inv_cancel₀ (zpow_ne_zero _ tau_ne_zero),
    one_smul]

private lemma dual_c_rat (h : IsRationalPoint ℚ (X.jump conjGal)) :
    IsRationalPoint ℚ ((X.dual.tateTwist (archTate _) (m+1)).jump conjGal) := by
  intro σ hσ
  rw [RSys.tateTwist_jump, RSys.dual_jump,twist_smul_gl,twist_glDual,h _ hσ,
    archTate_conj, twist_zpow, show twist σ (-1 : ℂˣ) = -1 from
      Units.ext (show σ (-1) = -1 by simp)]

private lemma dual_jump (σ : GalC) {v w x : I → ℂ}
    (h : MatStable (X.jump σ).val (Submodule.span ℂ {v,w}))
    (hv : v ⬝ᵥ x = 0) (hw : (sgn m • w) ⬝ᵥ x = 0) :
    let y := ((X.dual.tateTwist (archTate _) (m+1)).jump σ).val *ᵥ x
    v ⬝ᵥ y = 0 ∧ (sgn m • w) ⬝ᵥ y = 0 := by
  rw [smul_dotProduct, smul_eq_zero] at hw
  have hz := hw.resolve_left (show sgn m ≠ 0 by simp [sgn])
  intro y
  have hy {z} (hmem : z ∈ Submodule.span ℂ {v,w}) : z ⬝ᵥ y = 0 := by
    obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp (h.inv hmem)
    dsimp only [y]
    rw [dotProduct_mulVec, RSys.tateTwist_jump, RSys.dual_jump,gl_smul_val,glDual_val,
      vecMul_smul,vecMul_transpose, ← e, smul_dotProduct,add_dotProduct,
      smul_dotProduct,smul_dotProduct,hv,hz]
    simp
  exact ⟨hy (Submodule.subset_span (.inl rfl)),
    hy (Submodule.smul_mem _ _ (Submodule.subset_span (.inr rfl)))⟩
end

variable {M : ℕ} (S : CurveModel M) (r : S.pairCell.Frames (algebraMap ℚ ℂ) 1 I)

abbrev relDual (m : ℕ) : RSys ⊥ HT I :=
  (r.arch ⊥).dual.tateTwist (archTate _) (m+1)

variable [Mixed]

structure RelativeQuotient (O : Orbit) (m : ℕ) where
  V : RSys ⊥ HT O.Ax
  W : PureWitness O m V
  mu : W.MuModel
  p : Matrix O.Ax I ℂ
  hom : (S.relDual r m).IsHom V p
  test (f : O) : (W.test * p) f = S.topVec r f.val
  lift (x) : ∃ y ∈ S.loopSpan r, p *ᵥ y = x

variable [Extraction] [GaloisTheory] [Weight.Theory] [ArchTheory] [ConjJump] [ArchTheorem]

private def input (O : Orbit) (m : ℕ) (h : O.level ∣ M) :
    QuotientInput O m (S.relDual r m) (Gamma1 M) := by
  have hf (f : O) : f.val.level ∣ M := by rwa [Orbit.level_eq]
  refine {
    t := .of (fun f => S.topVec r f.val)
    d := .of (fun f => sgn m • S.botVec r f.val)
    rational := dual_c_rat _ _ (S.rational_c r)
    flip := ?_
    unflip := ?_
    real := ?_
    hol := ?_
    anti := ?_
    jump := fun σ f x => dual_jump _ m _ (S.jump_stable r σ (hf f))
    gal := ?_
    mu := ?_
    subgroup := gamma1_le h
    cycles := S.symCoord r
    rat := S.rat_symCoord r
    periods := ?_
    span := ?_
  }
  · ext f i; exact congrFun (dual_c_vec _ m (S.c_botVec r (hf f))) i
  · ext f i
    change ((sgn m • S.botVec r f.val) ᵥ* _) i = S.topVec r f.val i
    rw [smul_vecMul,dual_c_vec _ _ (S.c_topVec r (hf f)),smul_smul,sgn_twice,one_smul]
  · intro f
    change _ = sgn m • sgn m • S.botVec r (O.bar f).val
    rw [smul_smul,sgn_twice,one_smul, botVec, Orbit.bar_val, Newform.bar_bar]
    rfl
  · intro t
    ext f i
    exact congrFun (dual_T_vec _ m t _ (holType m) (by ext <;> simp [holType]; omega)
      (S.T_top_bottom r f.val t).1) i
  · intro t
    ext f i
    exact congrFun (dual_T_vec (r.arch ⊥) m t (0,1) (holType m).swap
      (by ext <;> simp [holType]; omega) (v := sgn m • S.botVec r f.val)
      (by rw [mulVec_smul,(S.T_top_bottom r f.val t).2, smul_comm])) i
  · intro σ f
    obtain ⟨a,b,e⟩ := S.twist_topVec r σ.toRingEquiv (hf f)
    refine ⟨a,b * sgn m,?_⟩
    change _ = a • S.topVec r (O.gal σ f).val +
      (b * sgn m) • sgn m • S.botVec r (O.gal σ f).val
    rw [smul_smul,mul_assoc,sgn_twice,mul_one,Orbit.gal_val]
    exact e
  · intro σ f
    dsimp only
    change twist σ.toRingEquiv (tau^(m+1) • (S.topVec r f.val ᵥ* _)) =
      tau^(m+1) • (S.topVec r (O.gal σ f).val ᵥ* _)
    rw [Orbit.gal_val,dual_dR_vec,dual_dR_vec]
    exact S.gal_period_topVec r σ.toRingEquiv (hf f)
  · intro γ
    funext f
    exact (S.dotProduct_symCoord r γ _).trans (S.symTest_topVec r (hf f) γ)
  · intro u v
    obtain ⟨x,hx,hu,hv⟩ := S.loop_surj r h u (sgn m • v)
    refine ⟨x,hx,funext hu,funext fun f => ?_⟩
    change (sgn m • S.botVec r f.val) ⬝ᵥ x = _
    rw [smul_dotProduct,hv,Pi.smul_apply,smul_smul,sgn_twice,one_smul]

theorem relative_quotient (O : Orbit) (m : ℕ) (h : O.level ∣ M) :
    Nonempty (S.RelativeQuotient r O m) := by
  have := S.neZero
  obtain ⟨V,p,W,hp,ht,hm,hl⟩ := (input S r O m h).quotient
  exact ⟨⟨V,W,hm,p,hp,fun f => congrArg (fun t => t f) ht, hl⟩⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Cell Groups Elliptic Elliptic.CurveModel MumfordTate Geo

/-! ### Projection from compact homology -/

private def switched {O : Orbit} (f : O) : Forms O.level :=
  (-f.val.w) • raiseForm O.level (O.bar f).val

private theorem fricke_switched [GaloisTheory] [FrickeTheory] {O : Orbit} (f : O) :
    fricke O.level (switched f) = f.val := by
  have e : ⇑(switched f) = fricke O.level f.val := by
    change (-f.val.w) • ⇑(raiseForm _ _) = _
    rw [coe_raiseForm (by rw [Orbit.level_eq]), Orbit.bar_val, ← FrickeTheory.scalar,
      ← Orbit.level_eq f]
  rw [e]
  exact (slash_W_twice (NeZero.pos O.level) 2 f.val).trans (by simp)

local notation "qι" => algebraMap ℚ ℂ

attribute [local irreducible] Cell.coh Cx.Hom.H AlgebraicGeometry.SFT.extractB

theorem CompactProjection.assemblyStep
    [Mixed] [Extraction] [GaloisTheory] [Weight.Theory] [FrickeTheory]
    [ArchTheory] [ConjJump] [ArchTheorem] [Frames.Existence] : CompactProjection := by
  constructor
  intro O m S J _ _ s
  obtain ⟨i,⟨r⟩⟩ := Frames.Existence.fin S.pairCell qι 1
  obtain ⟨q⟩ := S.relative_quotient r O m dvd_rfl
  obtain ⟨w,pt,re⟩ := q.W.change_tests q.mu O.fricke_lattice

  -- Forgetful map.
  let A := pullMat qι (inCone (singleMap S.bd)) r.b s.b
  have hA : (r.arch ⊥).IsHom (s.arch ⊥) A :=
    (archRule_natural _).pull .rat (inCone (singleMap S.bd)) r s
  have A_B (v) : s.B (A *ᵥ v) = S.forget (r.B v) := by
    rw [Frames.B_apply, ← (Frames.expresses_pull _ r s).mulVec, Frames.B_apply,map_sum]
    simp only [map_smul]
  let P := q.p * Aᵀ
  have hP (f : O) : s.B ((w.test * P) f) =
      S.forget (S.cuspClass (switched f)) := by
    change s.B (w.test f ᵥ* (q.p * Aᵀ)) = _
    rw [re, ← vecMul_vecMul, vecMul_transpose, A_B,smul_vecMul]
    change S.forget (r.B (_ • (q.W.test * q.p) _)) = _
    rw [q.test,topVec, ← map_smul,B_cuspVec]
    rfl

  refine ⟨{
    V := q.V, W := w, point := pt, pi := P
    hom := q.hom.comp (hA.dual.tateTwist _ _)
    surj := ?_
    mem f := by rw [hP]; apply forget_cuspClass_mem
    test f z := ?_
  }⟩
  · intro x
    have hl : S.loopSpan r ≤ Aᵀ.mulVecLin.range := by
      rw [← dotPerp_ker]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨γ,hγ,rfl⟩
      refine mem_dotPerp.mpr fun v hv => ?_
      rw [LinearMap.mem_ker,mulVecLin_apply] at hv
      rw [dotProduct_comm,dotProduct_symCoord,S.symTest_loop hγ (by rw [← A_B,hv,map_zero])]
    obtain ⟨y,hy,e⟩ := q.lift x
    obtain ⟨z,rfl⟩ := hl hy
    exact ⟨z,(mulVec_mulVec ..).symm.trans e⟩
  · simp only [hP,extractB_cuspClass,df_pointUnif,fricke_switched]; rfl

end OAI.NumberTheory.Transcendence.MixedTate.Modular
