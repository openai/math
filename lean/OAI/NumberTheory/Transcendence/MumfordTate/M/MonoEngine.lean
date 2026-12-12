module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoCalibration
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoFarmLive
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# The farm engine

Finishing the passage from the farm input to premeasurement,
including the subquotient assertions on gauge systems.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Cell Betti Groups Matrix Module Function

variable [HBFinite]

local notation "s" => algebraMap ℚ ℂ

private lemma feed {m : Type} [Fintype m] [DecidableEq m]
    (V : GSys s m) {X : SchFT ℚ} {i : ℤ} (r : ℕ)
    (p : (m → ℚ) →ₗ[ℚ] cohom ℚ (X.pt ratCx) i)
    (q : (m → ℂ) →ₗ[ℂ] cohom ℂ (X.pt ratCx) i)
    (bc : ∀ x, q (s ∘ x) = extendH ℚ ℂ _ _ (p x))
    (act : ∀ (g : Gauge s) x,
      g.ordinary X i (q x) = g.chi ^ r • q ((V.T g).val *ᵥ x))
    {n : Type} [DecidableEq n] [Fintype n]
    (b : (single X).BBasis s i n) :
    let Y := ((single X).gsys s i b).tateTwist (GSys.tate s) r
    (Injective p → V.Subquotient Y) ∧ (Surjective p → Y.Subquotient V) := by
  intro Y

  let d := ordinaryBasis X s i b
  let A := LinearMap.toMatrix' (d.equivFun.toLinearMap ∘ₗ q)
  have f x : A *ᵥ x = d.equivFun (q x) := LinearMap.toMatrix'_mulVec ..
  have rat : IsRationalPoint ℚ A := by
    intro σ h
    ext k j
    obtain ⟨y,ey⟩ := (singleB ratCx ℚ i X).surjective (p (Pi.single j 1))
    have e : A k j = s (b.repr y k) := by
      have hz : s ∘ Pi.single j (1:ℚ) = (Pi.single j 1 : m → ℂ) := by
        ext l
        by_cases l = j <;> simp [*]
      change (d.repr (q (Pi.single j 1))) k = _
      rw [← hz,bc, ← ey, ← singleB_castB]
      unfold d
      rw [ordinaryBasis,Basis.map_repr,LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply,castBasis_repr]
    change σ (A k j) = A k j
    rw [e]
    exact h _

  have hom : V.IsHom Y A := by
    refine GSys.isHom_iff.mpr ⟨rat, fun g => ext_of_mulVec_single fun j => ?_⟩
    have t : (Y.T g).val =
        (g.chi ^ r)⁻¹ • LinearMap.toMatrix d d (g.ordinary X i) := by
      unfold Y d
      rw [g.toMatrix_ordinary,RSys.tateTwist_T,zpow_natCast,gl_smul_val,Units.val_pow_eq_pow_val,
        GSys.tate_gl1,inv_pow,gsys_T,g.val_gl]
    rw [← mulVec_mulVec, ← mulVec_mulVec, f,f,t,Matrix.smul_mulVec,
      Basis.equivFun_apply,Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr]
    rw [act, map_smul]
    exact (inv_smul_smul₀ (pow_ne_zero _ g.chi_ne_zero) _).symm
  replace f : A.mulVec = d.equivFun ∘ q := funext f
  have h := isBaseChange_extendH_pt ℚ ℂ X ratCx i
  constructor
  · intro hi
    apply RSys.Subquotient.of_mono hom
    rw [f]
    exact d.equivFun.injective.comp
      (Reader.bc_injective ((IsBaseChange.linearMap ℚ ℂ).finitePow m) h p q bc hi)
  · intro hs
    apply RSys.Subquotient.of_epi hom
    rw [f]
    apply d.equivFun.surjective.comp
    intro x
    change x ∈ LinearMap.range q
    induction x using h.inductionOn with
    | tmul x =>
      obtain ⟨y,rfl⟩ := hs x
      exact ⟨_,bc y⟩
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul _ _ hx => exact Submodule.smul_mem _ _ hx

namespace TameFamily

open Limits

variable {F : Farm} (G : TameFamily F)

omit [HBFinite] in
lemma parameter_projective (P : SchFT ℚ) (g : G.S.X ⟶ P.X)
    (h : IsClosedImmersion (prod.lift G.p.hom g)) : IsProjective g := by
  have sq : IsPullback prod.fst prod.snd F.X.π P.π :=
    IsPullback.mk' (Subsingleton.elim ..)
      (fun _ _ _ h₁ h₂ => prod.hom_ext h₁ h₂)
      (fun _ a b _ => ⟨prod.lift a b,prod.lift_fst ..,prod.lift_snd ..⟩)
  have : IsProjective (prod.snd : F.X.X ⨯ P.X ⟶ _) :=
    MorphismProperty.of_isPullback sq F.projective
  have := IsProjective.of_isClosedImmersion (prod.lift G.p.hom g)
  rw [← prod.lift_snd G.p.hom g]
  infer_instance

omit [HBFinite] in
lemma quasi : IsQuasiProjective G.S.π := by
  obtain ⟨P,_,g,_,_,_,_,_,h,_⟩ := G.algebraic
  have := IsQuasiProjective.of_affine P.π
  have := G.parameter_projective P g h
  have := IsProjective.isQuasiProjective g
  rw [Subsingleton.elim G.S.π (g ≫ P.π)]
  infer_instance

omit [HBFinite] in
lemma ontoAffine_cast (i : ℤ) (x) :
    G.ontoAffine ℂ i (extendH ℚ ℂ _ _ x) =
      extendH ℚ ℂ _ _ (G.ontoAffine ℚ i x) := by
  apply (G.locOut_bijective ℂ le_rfl i).1
  rw [pull_ontoAffine, ← extendH_pullH, ← extendH_pullH, pull_ontoAffine]

lemma ontoAffine_act (g : Gauge s) (i : ℤ) (x) :
    g.ordinary F.A i (G.ontoAffine ℂ i x) =
      G.ontoAffine ℂ i (g.ordinary G.S i x) := by
  apply (G.locOut_bijective ℂ le_rfl i).1
  rw [← g.ordinary_pull (G.pOpen F.U),pull_ontoAffine,pull_ontoAffine]
  exact g.ordinary_pull (G.inc F.U) _

lemma Readout.affine {G : TameFamily F} {S : Setup} (r : G.Readout S)
    {n : Type} [DecidableEq n] [Fintype n] (b : (single F.A).BBasis s F.d n) :
    (((single F.A).gsys s F.d b).tateTwist (GSys.tate s) F.r).Subquotient S.univ := by
  refine (feed S.univ F.r _ (G.ontoAffine ℂ F.d ∘ₗ r.Qc) ?_ ?_ b).2 r.onto
  · intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,r.bc,castEnv,ontoAffine_cast]
  · intro g x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,ontoAffine_act,r.act,map_smul]

end TameFamily

theorem FarmEngine.assemblyStep [AnRegular] [Poincare] [KunB] [Cube.BettiPair] [Survival]
    (hr : RichRestriction) (wl : WeakLefschetz.Affine) :
    FarmEngine := by
  intro F G curves v live _ p n _ _ b
  obtain ⟨S,h,⟨r⟩⟩ := G.readout hr wl curves v live p
  obtain ⟨m,u,_⟩ := (single G.S).exists_integralBasis ratCx F.d
  exact ⟨S,h,r.affine b,G.S,m,u,G.smooth,G.quasi,
    (feed S.univ F.r r.Q r.Qc r.bc r.act u).1 r.inj⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
