module

public import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# First comparison on affine curves

Reduction to the cover case by explicit patching on two principal opens.
There are separate injectivity and surjectivity arguments in that order;
this enables using injectivity for the overlap when proving surjectivity.
-/

noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

namespace PerfectProof

section Paths

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}

def pull (f : C(X, Y)) (e : f x = y) : LoopChar y →ₗ[ℂ] LoopChar x where
  toFun v := LoopChar.mk (fun γ => v ((γ.map f).cast e.symm e.symm)) (by
    subst y
    rintro ⟨γ⟩ ⟨δ⟩
    exact (LoopChar.pull f v).trans (.mk γ) (.mk δ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_comp (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z))
    (ef : f x = y) (eg : g y = z) (eh : h x = z)
    (comm : ∀ a, g (f a) = h a) (v : LoopChar z) :
    pull f ef (pull g eg v) = pull h eh v := by
  subst y z
  ext γ
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => v (.mk q)) (Path.ext (funext fun i => comm (p i)))

def pullEquiv (f : X ≃ₜ Y) (x : X) : LoopChar (f x) ≃ₗ[ℂ] LoopChar x where
  __ := pull ⟨_, f.continuous⟩ (show f x = f x from rfl)
  invFun := pull ⟨_, f.symm.continuous⟩ (f.symm_apply_apply x)
  left_inv v := by
    refine (pull_comp ⟨_, f.symm.continuous⟩ ⟨_, f.continuous⟩ (.id _)
      (f.symm_apply_apply x) rfl rfl f.apply_symm_apply v).trans ?_
    ext γ; obtain ⟨_⟩ := γ; rfl
  right_inv v := by
    refine (pull_comp ⟨_, f.continuous⟩ ⟨_, f.symm.continuous⟩ (.id _)
      (x := x) rfl (f.symm_apply_apply x) rfl f.symm_apply_apply v).trans ?_
    ext γ; obtain ⟨_⟩ := γ; rfl

lemma pullEquiv_apply (f : X ≃ₜ Y) (x : X) (v) (p : πpath x x) :
    pullEquiv f x v p = v (p.map ⟨_, f.continuous⟩) := by obtain ⟨_⟩ := p; rfl

lemma pull_injective (f : C(X, Y)) (e : f x = y)
    (h : Function.Surjective (fun γ : πpath x x => γ.map f)) :
    Function.Injective (pull f e) := by
  subst y
  intro v w h'
  ext γ
  obtain ⟨⟨γ⟩, rfl⟩ := h γ
  exact DFunLike.congr_fun h' (.mk γ)

end Paths

attribute [local instance] analyticCurve

variable [CurveTopo]

local notation "pt" => Sol (RingHom.id ℂ)

variable {A B : Type} [CommRing A] [Algebra ℂ A] [SmoothCurve ℂ A]
  [CommRing B] [Algebra ℂ B] [SmoothCurve ℂ B]

open HdR

lemma kills_D (x : pt A) (a : A) : formIntegral x (D ℂ A a) = 0 :=
  LoopChar.ext fun _ => by simp

lemma natural [Algebra A B] [IsScalarTower ℂ A B]
    {x : pt A} {y : pt B} (e : y.restrict A = x) (w : Ω[A⁄ℂ]) :
    formIntegral y (omegaPull ℂ A B w) =
      pull (Sol.restrictC A) e (formIntegral x w) := by
  subst x
  ext γ
  obtain ⟨p⟩ := γ
  rw [← omegaMap_eq_pull]
  exact (regularWord.restrict (A := A) (.mk p) [w]).symm

variable [ConnectedSpace (pt A)]

lemma D_inj (x : pt A) {a b : A}
    (h : D ℂ A a = D ℂ A b) (hx : x a = x b) : a = b := by
  have := CurveTopo.loc A (RingHom.id ℂ)
  have : PathConnectedSpace (pt A) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine ext_points (RingHom.id ℂ) fun y => ?_
  have := congrArg (fun w => regularWord (.mk (PathConnectedSpace.somePath x y)) [w]) h
  simpa only [regularWord.single_d, hx, sub_left_inj] using this

variable [PerfectCover]

lemma projection_exact (P : Projection ℂ A) (x : pt A) (y : pt P.B)
    (e : y.restrict A = x) (w : Ω[A⁄ℂ]) (h : formIntegral x w = 0) :
    ∃ b, D ℂ P.B b = omegaPull ℂ A P.B w ∧ y b = 0 := by
  have := (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  have hc : classOf ℂ P.B (omegaPull ℂ A P.B w) = 0 := by
    apply (PerfectCover.bijective P.B y).1
    rw [map_zero]
    change formIntegral y _ = 0
    rw [natural e, h, map_zero]
  obtain ⟨b, hb⟩ := (classOf_eq_zero _).mp hc
  exact ⟨b - algebraMap _ _ (y b), by simp [hb], by simp⟩

omit [ConnectedSpace (pt A)] [PerfectCover] [CurveTopo] in
lemma pair (x : pt A) :
    ∃ (T : Projection.Pair ℂ A) (y : pt T.R),
      y.restrict A = x ∧ (y.restrict T.P.B).restrict A = x ∧ (y.restrict T.Q.B).restrict A = x := by
  obtain ⟨T, h⟩ := Projection.Pair.exists_through (RingHom.id ℂ) {x}
  obtain ⟨y, rfl⟩ := h x (Finset.mem_singleton_self _)
  refine ⟨T, y, rfl, Sol.ext fun a => ?_, Sol.ext fun a => ?_⟩ <;>
    rw [Sol.restrict_apply, Sol.restrict_apply, Sol.restrict_apply,
      ← IsScalarTower.algebraMap_apply]

lemma vanishing (x : pt A) (w : Ω[A⁄ℂ]) (h : formIntegral x w = 0) :
    ∃ a, D ℂ A a = w := by
  obtain ⟨T, y, -, e, e'⟩ := pair x
  have := (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨p, hp, vp⟩ := projection_exact T.P x _ e w h
  obtain ⟨q, hq, vq⟩ := projection_exact T.Q x _ e' w h
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    apply D_inj y _ _
    · rw [← omegaPull_D, ← omegaPull_D, hp, hq, omegaPull_tower, omegaPull_tower]
    · exact vp.trans vq.symm
  obtain ⟨a, rfl, rfl⟩ := T.glue_funcs eq
  exact ⟨a, T.ext_forms (by rw [omegaPull_D, hp]) (by rw [omegaPull_D, hq])⟩

lemma projection_surj (P : Projection ℂ A) {x : pt A} {y : pt P.B}
    (e : y.restrict A = x) (v : LoopChar x) :
    ∃ w, formIntegral y w = pull (Sol.restrictC A) e v := by
  have := (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨w, h⟩ := (PerfectCover.bijective P.B y).2 (pull (Sol.restrictC A) e v)
  obtain ⟨w, rfl⟩ := classOf_surjective _ _ w
  exact ⟨w, h⟩

lemma bijective (x : pt A) : Function.Bijective (integral x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w h
    obtain ⟨w, rfl⟩ := classOf_surjective _ _ w
    exact (classOf_eq_zero w).mpr (vanishing x w h)
  · intro v
    obtain ⟨T, y, e₀, e, e'⟩ := pair x
    have := (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
    obtain ⟨p, hp⟩ := projection_surj T.P e v
    obtain ⟨q, hq⟩ := projection_surj T.Q e' v
    have hz : formIntegral y
        (omegaPull ℂ T.P.B T.R p - omegaPull ℂ T.Q.B T.R q) = 0 := by
      rw [map_sub, natural rfl, natural rfl, hp, hq, sub_eq_zero]
      trans pull (Sol.restrictC A) e₀ v
      · apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm
      · symm; apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.Q.B T.R a).symm
    obtain ⟨z, hz⟩ := vanishing y _ hz
    obtain ⟨a, b, rfl⟩ := T.split_funcs z
    have eq : omegaPull ℂ T.P.B T.R (p - D ℂ T.P.B a) =
        omegaPull ℂ T.Q.B T.R (q + D ℂ T.Q.B b) := by
      rw [map_add] at hz
      rw [map_sub, map_add, omegaPull_D, omegaPull_D, sub_eq_iff_eq_add, add_assoc,
        add_comm (D ℂ T.R (algebraMap _ _ b)), hz, add_sub_cancel]
    obtain ⟨w, hw, -⟩ := T.glue_forms eq
    refine ⟨classOf ℂ A w, ?_⟩
    change formIntegral x w = v
    apply pull_injective (Sol.restrictC A) e (T.P.surjective_path _ _ _)
    rw [← natural, hw, map_sub, hp, kills_D, sub_zero]

end PerfectProof

open PerfectProof

attribute [local instance] analyticCurve

private theorem perfectGeneral [CurveTopo] [PerfectCover]
    {k A B : Type} [Field k] [Algebra k ℂ] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra ℂ B] [IsScalarTower k ℂ B]
    [SmoothCurve k A] [SmoothCurve ℂ B]
    [ConnectedSpace (Sol (algebraMap k ℂ) A)]
    (f : A →ₐ[k] B) (hf : IsBaseChange ℂ (HdR.mapTo ℂ f))
    (e : Sol (RingHom.id ℂ) B ≃ₜ Sol (algebraMap k ℂ) A)
    (he : ∀ p a, e p a = p (f a)) (x : Sol (algebraMap k ℂ) A) :
    ∃ e : ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ, e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w] := by
  have : ConnectedSpace (Sol (RingHom.id ℂ) B) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨hf.equiv.trans
    ((LinearEquiv.ofBijective (HdR.integral _) (bijective (e.symm x))).trans
      (pullEquiv e.symm x)), ?_⟩
  intro w γ
  simp only [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul, HdR.mapTo_classOf,
    pullEquiv_apply, LinearEquiv.ofBijective_apply, HdR.integral_classOf]
  exact regularWord.homeo γ f e he [w]

public theorem Perfect.assemblyStep [CurveTopo] [PerfectCover] : Perfect where
  equiv_exists {k A} _ _ _ _ _ _ x := by
    let e : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol (algebraMap k ℂ) A :=
      Sol.tensorHomeomorph
    exact perfectGeneral _ (HdR.isBaseChange_tensor k ℂ A) e (fun _ _ => rfl) x

end OAI.NumberTheory.Transcendence.Curves
