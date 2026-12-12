module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.CuspHodge
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ConjJump
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Plane
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-!
# Relative classes and jumps

Newforms give top classes transforming well in Betti and de Rham
coordinates. Deduce via the CForms packet argument that their
planes are stable under jumps.
-/

@[expose] public section
noncomputable section

open Matrix CongruenceSubgroup
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel

open OAI.NumberTheory.Transcendence.MixedTate.Modular
open Geo Cell Groups MumfordTate

variable {M : ℕ} (S : CurveModel M)

local notation "qι" => algebraMap ℚ ℂ
local notation "F'" => S.pairCell.F qι 1 1
local notation "conjB" => S.pairCell.barB qι 1

/-- Raise a newform to level M; declared zero if level doesn't divide. -/
def raiseForm (M : ℕ) (f : Newform) : Forms M :=
  if h : f.level ∣ M then
    f.global.bundle ((invAt f.form).mono (gamma1_le h))
  else 0

theorem coe_raiseForm {f : Newform} (h : f.level ∣ M) : ⇑(raiseForm M f) = ⇑f := by
  rw [raiseForm, dite_eq_left h]
  rfl

theorem raiseForm_li {O : Orbit} (h : O.level ∣ M) :
    LinearIndependent ℂ (fun f : O => raiseForm M f.val) := by
  apply LinearIndependent.of_comp (coeLinear _ _)
  simpa only [Function.comp_def, show ∀ f : O, coeLinear _ _ (raiseForm M f.val) = ⇑f.val
    from fun f => coe_raiseForm (by rwa [Orbit.level_eq])] using O.linearIndependent

variable {I : Type} [Fintype I]
variable (r : S.pairCell.Frames qι 1 I)

open scoped MatrixGroups

/-- A Betti cycle test in coordinates. -/
def symCoord (γ : SL(2,ℤ)) (i : I) : ℂ := S.symTest γ (r.bc i)

theorem dotProduct_symCoord (γ : SL(2,ℤ)) (x : I → ℂ) :
    x ⬝ᵥ S.symCoord r γ = S.symTest γ (r.B x) := by
  simp only [Frames.B_apply, map_sum, map_smul]
  rfl

omit [Fintype I] in
theorem rat_symCoord (γ : SL(2,ℤ)) : IsRationalPoint ℚ (S.symCoord r γ) := by
  intro σ _
  ext i
  change σ.toRingHom.toAddMonoidHom _ = _
  rw [symCoord, ← S.symTest_post]
  simp only [Frames.bc, castB_apply, ← postS_comp_apply]
  congr 3
  exact DFunLike.ext _ _ (fun _ => map_ratCast σ _)

theorem symTest_twist (σ : GalC) (γ : SL(2,ℤ)) (x : I → ℂ) :
    S.symTest γ (r.B (twist σ x)) = σ (S.symTest γ (r.B x)) := by
  rw [← dotProduct_symCoord, ← dotProduct_symCoord]
  change _ = σ.toRingHom _
  rw [σ.toRingHom.map_dotProduct]
  exact congrArg _ (S.rat_symCoord r γ σ (.rat _)).symm

variable [Mixed]

/-- Relative coordinates of cusp forms. -/
def cuspVec : Forms M →ₗ[ℂ] (I → ℂ) :=
  r.bcBasis.equivFun.toLinearMap.comp S.cuspClass

theorem B_cuspVec (f : Forms M) : r.B (S.cuspVec r f) = S.cuspClass f := by
  rw [cuspVec, Frames.B_eq]; simp

def topVec (f : Newform) : I → ℂ := S.cuspVec r (raiseForm M f)

theorem symTest_topVec {f : Newform} (h : f.level ∣ M) (γ : SL(2,ℤ)) :
    S.symTest γ (r.B (S.topVec r f)) = symbol γ f := by
  rw [topVec, B_cuspVec, symTest_cuspClass, coe_raiseForm h]

theorem topVec_ne {f : Newform} (h : f.level ∣ M) : S.topVec r f ≠ 0 := by
  intro he
  have : raiseForm M f = 0 := S.cuspClass_injective (by
    rw [map_zero, ← B_cuspVec S r, ← topVec, he, map_zero])
  exact f.ne_zero (by rw [← coe_raiseForm h, this]; rfl)

variable [Extraction]

theorem B_twist_conj (x : I → ℂ) : r.B (twist conjGal x) = conjB (r.B x) :=
  sub_eq_zero.mp (S.symTest_inj fun γ => by
    rw [map_sub, symTest_twist, symTest_bar]; exact sub_self _)

variable [DecidableEq I]

private theorem gal_F (σ : GalC) (x : F') :
    ∃ f g : Forms M, x.val = S.cuspClass f ∧
      twist σ (r.period.val *ᵥ S.cuspVec r f) = r.period.val *ᵥ S.cuspVec r g ∧
      ∀ n, σ (coeffLinear M n f) = coeffLinear M n g := by
  induction x using (S.pairCell.isBC_periodF qι 1 1).induction with
  | add x y hx hy =>
    obtain ⟨f,g,hf,hg,h⟩ := hx
    obtain ⟨f',g',hf',hg',h'⟩ := hy
    exact ⟨f+f',g+g', by simp [hf,hf', mulVec_add, twist_add, hg,hg',h,h']⟩
  | smul c x =>
    obtain ⟨f,hf,-,h⟩ := S.periodF_cuspClass x
    have ep : r.period.val *ᵥ S.cuspVec r f = fun j => qι (r.d.repr x.val j) := by
      apply r.bijective_D.injective
      rw [Frames.D_period, Frames.D_repr, B_cuspVec, hf]
    refine ⟨c • f, σ c • f, by rw [map_smul, ← hf]; rfl, ?_, fun n => ?_⟩
    · rw [map_smul, map_smul, mulVec_smul, mulVec_smul, twist_smul, ep]
      exact congrArg (σ c • ·) (funext fun j => map_ratCast _ _)
    · rw [map_smul, map_smul (coeffLinear _ _), smul_eq_mul, map_mul,
        show σ (coeffLinear M n f) = _ from h σ n]
      rfl

variable [GaloisTheory]

theorem gal_period_topVec (σ : GalC) {f : Newform} (h : f.level ∣ M) :
    twist σ (r.period.val *ᵥ S.topVec r f) =
      r.period.val *ᵥ S.topVec r (f.gal (galCEqv σ)) := by
  obtain ⟨f',g,hf,hg,he⟩ := S.gal_F r σ ⟨_,S.cuspClass_mem (raiseForm M f)⟩
  obtain rfl := S.cuspClass_injective hf
  have e : raiseForm M (f.gal (galCEqv σ)) = g := by
    refine coeff_ext fun n _ => ?_
    change _ = coeffLinear M n g
    rw [← he]
    change _ = σ (coeff _ _)
    rw [coe_raiseForm h, coe_raiseForm (by rwa [GaloisTheory.gal_level])]
    exact GaloisTheory.gal_a _ _ _
  rw [topVec, topVec, e, hg]

local notation "X'" => r.arch ⊥
local notation "c'" => RSys.jump X' conjGal

theorem jump_topVec (σ : GalC) {f : Newform} (h : f.level ∣ M) :
    ((X').jump σ).val *ᵥ twist σ (S.topVec r f) = S.topVec r (f.gal (galCEqv σ)) := by
  apply minj_gl r.period
  rw [mulVec_mulVec, ← Units.val_mul, RSys.jump, Frames.arch_P, mul_inv_cancel_left]
  change twist σ r.period.val *ᵥ _ = _
  rw [← twist_matrix_mulVec, gal_period_topVec S r σ h]

/-- Companion under the jump at conjugation. -/
def botVec (f : Newform) : I → ℂ := twist conjGal (S.topVec r f.bar)

theorem c_botVec {f : Newform} (h : f.level ∣ M) :
    (c').val *ᵥ S.botVec r f = S.topVec r f := by
  rw [botVec, jump_topVec _ _ _ (by rwa [Newform.bar, GaloisTheory.gal_level])]
  exact congrArg _ f.bar_bar

omit [Mixed] [Extraction] [GaloisTheory] in
theorem rational_c [ConjJump] : IsRationalPoint ℚ c' :=
  ConjJump.rat r (Subsingleton.elim ..)

theorem c_topVec [ConjJump] {f : Newform} (h : f.level ∣ M) :
    (c').val *ᵥ S.topVec r f = S.botVec r f := by
  have e := congrArg (twist conjGal) (S.jump_topVec r conjGal h)
  rw [twist_matrix_mulVec, (S.rational_c r).gl_val _ (.rat _),
    show twist conjGal (twist conjGal (S.topVec r f)) = _ from
      funext (fun i => starRingEnd_self_apply (S.topVec r f i))] at e
  exact e

omit [DecidableEq I] in
theorem twist_topVec [Weight.Theory] (σ : GalC) {f : Newform} (h : f.level ∣ M) :
    ∃ a b : ℂ, twist σ (S.topVec r f) =
      a • S.topVec r (f.gal (galCEqv σ)) + b • S.botVec r (f.gal (galCEqv σ)) := by
  obtain ⟨a,b,e⟩ := S.symbols_gal (galCEqv σ) f h
  have hg : (f.gal (galCEqv σ)).level ∣ M := by rwa [GaloisTheory.gal_level]
  refine ⟨a,b,r.bijective_B.injective (sub_eq_zero.mp (S.symTest_inj fun γ => ?_))⟩
  rw [map_sub, symTest_twist, symTest_topVec _ _ h, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, symTest_topVec _ _ hg,
    botVec, symTest_twist, symTest_topVec _ _ (by rwa [Newform.bar, GaloisTheory.gal_level])]
  exact sub_eq_zero.mpr (e γ)

variable [ArchTheory]

omit [GaloisTheory] in
theorem T_top_bottom (f : Newform) (t : HT) :
    ((X').T t).val *ᵥ S.topVec r f = hodgeChar (1,0) t • S.topVec r f ∧
    ((X').T t).val *ᵥ S.botVec r f = hodgeChar (0,1) t • S.botVec r f := by
  have hw : r.mhs.W 1 = ⊤ := by rw [Frames.mhs_W, Frames.W, S.W_top, Submodule.comap_top]
  have hf : r.mhs.F 0 = ⊤ := by
    rw [Frames.mhs_F, Frames.F, F_eq_top _ _ _ le_rfl, Submodule.comap_top]
  have h (g : Newform) : S.topVec r g ∈ r.mhs.F 1 := by
    rw [Frames.mhs_F, Frames.mem_F, topVec, B_cuspVec]
    apply cuspClass_mem
  constructor <;>
    refine r.mhs.action_mulVec _ (inf_le_delignePiece _ _ _ _ ?_)
  · change _ ∈ r.mhs.W 1 ⊓ _ ⊓ conjSub (r.mhs.F 0)
    rw [hw,hf,map_top,top_inf_eq,inf_top_eq]; exact h _
  · change _ ∈ r.mhs.W 1 ⊓ r.mhs.F 0 ⊓ _
    rw [hw,hf,top_inf_eq,top_inf_eq,botVec,conjSub_eq_twistSub,twist_mem_twistSub]
    exact h _

variable [Weight.Theory] [ConjJump]

/- Use the CForms.Packet API. It takes systems with extra arithmetic data
slots; here only the archimedean slots are used. -/

private def enlarged : Sys ⊥ I :=
  (X').restrict ⊥ (fun | .hod t => t | _ => 1)

private def packet : CForms.Packet (enlarged S r) 0 M where
  hol f := S.topVec r (Weight.two f)
  rat := S.rational_c r
  ne_zero _ h := S.topVec_ne r h
  hod f _ t := by
    simpa [hodgeChar_apply] using! (S.T_top_bottom r (Weight.two f) t).1
  hod' f h t := by
    change _ *ᵥ ((c').val *ᵥ _) = _ • ((c').val *ᵥ _)
    rw [c_topVec _ _ h]
    simpa [hodgeChar_apply] using! (S.T_top_bottom r (Weight.two f) t).2
  jump f h σ := by
    rw [← Weight.gal_two]
    exact S.jump_topVec r σ h
  betti f h σ := by
    obtain ⟨a,b,e⟩ := S.twist_topVec r σ (f := Weight.two f) h
    rw [← Weight.gal_two]
    refine Submodule.mem_span_pair.mpr ⟨a,b,?_⟩
    change _ + b • ((c').val *ᵥ _) = _
    rw [c_topVec _ _ (by rwa [GaloisTheory.gal_level])]
    exact e.symm

theorem jump_stable [ArchTheorem] (σ : GalC) {f : Newform} (h : f.level ∣ M) :
    MatStable ((X').jump σ).val (Submodule.span ℂ {S.topVec r f, S.botVec r f}) := by
  obtain ⟨f,rfl⟩ := Weight.two.surjective f
  have c := ArchTheorem.comparison bot_le (r.arch_geometric bot_le .rat)
  rw [← S.c_topVec r h]
  exact (packet S r).stable_jump_of_conj f h zClosed_glSubStabilizer σ
    (c.twists ((X').jump_mem_group (.bot σ)) _)

/-! ### Spanning by loops -/

/-- Span of the loop tests. -/
def loopSpan : Submodule ℂ (I → ℂ) :=
  Submodule.span ℂ (S.symCoord r '' (Gamma1 M : Set _))

omit [DecidableEq I] [ArchTheory] [ConjJump] [Weight.Theory] in
theorem loop_surj {O : Orbit} (h : O.level ∣ M) (u v : O → ℂ) :
    ∃ x ∈ S.loopSpan r, (∀ f : O, S.topVec r f.val ⬝ᵥ x = u f) ∧
      ∀ f : O, S.botVec r f.val ⬝ᵥ x = v f := by
  let A : Matrix O.Ax I ℂ :=
    .of (Sum.elim (fun f => S.topVec r f.val) (fun f => S.botVec r f.val))
  suffices (S.loopSpan r).map A.mulVecLin = ⊤ by
    obtain ⟨x,hx,e⟩ := this.ge (Submodule.mem_top (x := Sum.elim u v))
    exact ⟨x,hx,fun f => congrFun e (.inl f), fun f => congrFun e (.inr f)⟩
  by_contra hm
  obtain ⟨l,hl,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hm)
  obtain ⟨a,rfl⟩ := (dotProductEquiv _ _).surjective l
  let F (f : O) := raiseForm M f.val
  have e : r.B (a ᵥ* A) =
      S.cuspClass (∑ f, a (.inl f) • F f) +
      conjB (S.cuspClass (∑ f, conj (a (.inr f)) • F (O.bar f))) := by
    rw [vecMul_eq_sum, Fintype.sum_sum_type, map_add]
    have el (f) : A (.inl f) = S.topVec r f.val := rfl
    have er (f) : A (.inr f) = S.botVec r f.val := rfl
    simp only [el,er,F,Orbit.bar_val,RingHom.id_apply,
      topVec, botVec, map_sum, map_smulₛₗ, starRingEnd_self_apply, B_twist_conj, B_cuspVec]
  obtain ⟨h₁,h₂⟩ := S.detect_class _ _ (fun γ hγ => by
    rw [← e, ← dotProduct_symCoord, ← dotProduct_mulVec]
    exact hle ⟨_, Submodule.subset_span ⟨γ,hγ,rfl⟩, rfl⟩)
  apply hl
  rw [map_eq_zero_iff _ (dotProductEquiv _ _).injective]
  funext i
  cases i with
  | inl f => exact Fintype.linearIndependent_iff.mp (raiseForm_li h) _ h₁ f
  | inr f =>
    exact (map_eq_zero _).mp (Fintype.linearIndependent_iff.mp
      ((raiseForm_li h).comp _ O.bar.injective) _ h₂ f)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurveModel
