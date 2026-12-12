module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtractB
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ConeIntegral
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Angular
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodDlog
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # The F lift on a cone -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.Zeta

open Cell Analytic Geo Betti Elliptic Kernel

local notation "s" => algebraMap ℚ ℂ

abbrev FB (A : CellQ) (i : ℤ) : Submodule ℂ (H A i) := A.F s i i

abbrev extract (X : SchFT ℚ) (i : ℤ) : FB (S X) i →ₗ[ℂ] QForm X := X.extractB s i

variable {A B : CellQ} {X Y : SchFT ℚ} {i : ℤ}

def back [Comparison] (f : A ⟶ B) : FB B i →ₗ[ℂ] FB A i :=
  (hPull f).restrict (fun _ => pullB_mem_F f)

private lemma back_periodF [Comparison] (f : A ⟶ B) (y : B.FD i i) :
    back f (B.periodF s i i y) =
      A.periodF s i i ⟨_, pullD_mem_FD f y.prop⟩ :=
  Subtype.ext ((periodF_val ..).trans (period_pullD ..)).symm

section Cone

variable [Smooth X.π] [IsQuasiProjective X.π] [Smooth Y.π] [IsQuasiProjective Y.π]
  (f : S X ⟶ S Y)

lemma effective_cone : (Cell.cone f).EffectiveSQP := by
  constructor
  · rintro (_ | _) <;> assumption
  · rintro (_ | _) <;> assumption
  · rintro (_ | _)
    · exact zero_le_one (α := ℤ)
    · exact le_rfl

variable [Comparison] [Extraction]

attribute [local irreducible]
  DiffSpace.sections DiffSpace.derived
  extractD SFT.extractD Cell.fromForms
  Geo.toForm

private lemma coneIntegralFD (x : (Cell.cone f).FD i i) :
    ConeIntegral ((Cell.cone f).period s i x.val)
      (asForm s (Y.extractD i ⟨_, pullD_mem_FD (inCone f) x.prop⟩)) := by
  let C := Cell.cone f
  let α := C.extractD i x
  let η := Y.extractD i ⟨_, pullD_mem_FD (inCone f) x.prop⟩
  let τ := (viaIntegration (SFT.anPlotFunctor Qc)).comp (toForm s)
  have αinr : α.val (.inr ()) i = η := by
    rw [← val_pull_inCone]
    unfold α η
    rw [pull_extractD s (effectiveSQP_single Y) (effective_cone f), Y.extractD_apply]
    rfl
  have αinl : α.val (.inl ()) (i-1) = 0 :=
    (asLog_extractD s (effective_cone f) x _ _).2 (by omega)
  have I : leadInt f i (asForm s η) = (C.cohNat τ).f i α := by
    change lead smoothCx f i (smInt i (asForm s η)) = _
    apply lead_ext
    · rw [lead_inr, val_cohNat, αinr, asForm_eq]
      rfl
    · rw [lead_inl, val_cohNat, αinl, map_zero]
  have αcy := cycle_extractD s (effective_cone f) x
  constructor
  · rw [I]; exact αcy.map _
  · rw [I, ← Cx.Hom.H_cl _ αcy]
    have p := C.viaRestrictSmooth_period_fromForms s (effective_cone f).smooth
      ((C.coh (NΓ ℚ)).cl α)
    rw [fromForms_extractD s (effective_cone f)] at p
    exact p

/-- Extracting the bottom cocycle in a two-term cone.
In particular if a class on Y is killed by pullback along f,
one can apply this to the F-filtration lift, available by strictness. -/
lemma coneIntegral_extract (x : FB (Cell.cone f) i) :
    ConeIntegral x.val (extract Y i (back (inCone f) x)) := by
  induction x using ((Cell.cone f).isBC_periodF s i i).induction with
  | smul c y =>
    rw [map_smul, map_smul, back_periodF, extract, Y.extractB_periodF]
    exact (coneIntegralFD f y).smul c
  | add _ _ hx hy =>
    rw [map_add, map_add]
    exact hx.add hy

end Cone

/-! ## Bottom calculus -/

/-- The cohomology class is in top filtration; extracting gives this form. -/
structure Shows (x : Hs X i) (a : QForm X) : Prop where
  mem : x ∈ FB (S X) i
  eqn : extract X i ⟨x, mem⟩ = a

attribute [local irreducible] SFT.extractB

lemma shows (x : FB (S X) i) : Shows x.val (extract X i x) :=
  ⟨x.prop, rfl⟩

namespace Shows

variable {x y : Hs X i} {a b : QForm X}

lemma zero : Shows (0 : Hs X i) 0 :=
  ⟨Submodule.zero_mem _, map_zero (extract X i)⟩

lemma add (h : Shows x a) (g : Shows y b) : Shows (x+y) (a+b) := by
  rw [← h.eqn, ← g.eqn, ← map_add]
  exact ⟨add_mem h.mem g.mem, rfl⟩

lemma smul (c : ℂ) (h : Shows x a) : Shows (c • x) (c • a) := by
  rw [← h.eqn, ← map_smul]
  exact ⟨Submodule.smul_mem _ _ h.mem, rfl⟩

lemma sum {ι : Type*} (l : Finset ι) {z : ι → Hs X i} {c : ι → QForm X}
    (h : ∀ j, Shows (z j) (c j)) :
    Shows (∑ j ∈ l, z j) (∑ j ∈ l, c j) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j l hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj]; exact add (h j) ih

lemma unique (h : Shows x a) (g : Shows x b) : a = b :=
  h.eqn.symm.trans g.eqn

end Shows

/-- Package of inputs for the bottom calculus. -/
class Bottom : Prop extends Comparison, Extraction, DrCmp, GmPeriodDlog where
  mul {X : SchFT ℚ} [Smooth X.π] [IsQuasiProjective X.π]
    {i j k : ℤ} (e : i+j=k) (x : FB (S X) i) (y : FB (S X) j) :
    extract X i x * extract X j y ∈ LinearMap.range (extract X k)

attribute [local instance] met

variable [Bottom]

omit [Bottom] in
lemma qpGm : IsQuasiProjective (Gm ℚ).π :=
  IsQuasiProjective.of_affine _

lemma shows_ang : Shows ((Gm.hbEquiv Qc ℂ).symm 1) angular := by
  let X := Gm ℚ
  have := qpGm
  let x : FB (S X) 1 := (S X).periodF s 1 1
    ⟨_, X.dlogD_mem_FD (Gm.coord ℚ)⟩
  have he : (Gm.hbEquiv Qc ℂ) x.val = tatePeriod :=
    Gm.PeriodDlog.hbEquiv_period s
  have e : (Gm.hbEquiv Qc ℂ).symm 1 = tatePeriod⁻¹ • x.val := by
    apply (Gm.hbEquiv Qc ℂ).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, he, smul_eq_mul,
      inv_mul_cancel₀ tatePeriod_ne_zero]
  rw [e, angular]
  apply Shows.smul
  exact ⟨x.prop, X.extractB_dlogD s (Gm.coord ℚ)⟩

variable [Smooth X.π] [IsQuasiProjective X.π] [Smooth Y.π] [IsQuasiProjective Y.π]

omit [Bottom] [Smooth X.π] [Smooth Y.π] in
lemma qpProd : IsQuasiProjective (SFT.prod X Y).π := by
  rw [← (SFT.fst X Y).over]
  change IsQuasiProjective (Limits.pullback.fst X.π Y.π ≫ X.π)
  infer_instance

namespace Shows

variable {x : Hs X i} {a : QForm X} {j k : ℤ}

lemma closed (h : Shows x a) : Form.d a = 0 := by
  rw [← h.eqn]; exact X.closed_extractB ..

lemma class_eq (h : Shows x a) : formH i a = x := by
  apply plain.injective
  apply (qiso_restrictSmooth ℂ (X.pt Qc) i).1
  rw [int_formH _ h.closed, ← h.eqn]
  exact X.integralClass_extractB ..

omit [Smooth X.π] [IsQuasiProjective X.π] in
lemma deg (h : Shows x a) : a.HasDeg i := by
  rw [← h.eqn]; exact X.hasDeg_extractB ..

lemma pull (f : Y ⟶ X) (h : Shows x a) : Shows (sp f x) (QPull f a) := by
  rw [← h.eqn]
  exact ⟨pullB_mem_F (singleMap f) h.mem, (Y.pull_extractB s f ⟨x,h.mem⟩).symm⟩

lemma cup {y : Hs X j} {b : QForm X} (e : i+j=k) (h : Shows x a) (g : Shows y b) :
    Shows (Zeta.cup e x y) (a*b) := by
  obtain ⟨z, hz⟩ := Bottom.mul e ⟨x,h.mem⟩ ⟨y,g.mem⟩
  rw [h.eqn, g.eqn] at hz
  rw [← h.class_eq, ← g.class_eq, cup_formH e g.deg h.closed g.closed,
    ← hz, (shows z).class_eq]
  exact shows z

lemma prod {y : Hs Y j} {b : QForm Y} (e : i+j=k) (h : Shows x a) (g : Shows y b) :
    Shows (Zeta.prod e x y) (prodForm a b) := by
  have := qpProd (X := X) (Y := Y)
  rw [prod_cup]
  exact cup e (pull _ h) (pull _ g)

lemma cone {f : S Y ⟶ S X} {b : H (Cell.cone f) i} (hb : b ∈ FB (Cell.cone f) i)
    (h : Shows x a) (e : hPull (inCone f) b = x) :
    ConeIntegral b a := by
  subst x
  rw [← h.eqn]
  exact coneIntegral_extract f ⟨b, hb⟩

end Shows

end OAI.NumberTheory.Transcendence.MixedTate.Zeta
