module

public import OAI.NumberTheory.Langlands.Harmonic.Positivity
public import OAI.NumberTheory.Langlands.Harmonic.ModelE
public import OAI.NumberTheory.Langlands.Harmonic.MotionPanels

/-!
# Pairing and duality on quotients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena PTensor FundamentalCurve.Context CategoryTheory HeckeLFunctions

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {Γ : Type} [Group Γ] {n : ℕ}
  (s : Routine K Γ n)

private lemma tuft_scale {A : Arena} (a : Fin n → ℂ) (x : Fin n → A) :
    (List.ofFn fun i => a i • x i).prod = (∏ i, a i) • (List.ofFn x).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ (f := x),Fin.prod_univ_succ,List.prod_cons,List.prod_cons,
      ih,smul_mul_assoc,mul_smul_comm,smul_smul]

open TimeGroup

namespace Routine

omit [TopologicalSpace K]

/-- Character on top degree. -/
def orientation : Γ →* ℂˣ :=
  MonoidHom.toHomUnits {
    toFun g := ∏ i, (scale ((s.sub g).label i).z : ℂ)
    map_one' := by simp [s.one]
    map_mul' g h := by
      have hz i : ((s.sub (g*h)).label i).z =
          ((s.sub g).label i).z * ((s.sub h).label ((s.permutation g).symm i)).z := by
        rw [s.mul]
        rfl
      simp only [hz,scale_mul,Complex.ofReal_mul,Finset.prod_mul_distrib]
      rw [(s.permutation g).symm.prod_comp (fun i => (scale ((s.sub h).label i).z : ℂ))]
  }

lemma orientation_apply (g) :
    (s.orientation g : ℂ) = ∏ i, (scale ((s.sub g).label i).z : ℂ) := rfl

end Routine

lemma pullR_bouquet (g) :
    H.pullR (s.sub g) (H.bouquet n) = (s.orientation g : ℂ) • H.bouquet n := by
  have he : H.bouquet n = (List.ofFn H.e).prod := rfl
  rw [he,map_list_prod,List.map_ofFn,s.orientation_apply]
  simp only [Function.comp_def,pullR_e]
  rw [tuft_scale]
  congr 1
  apply List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm (s.permutation g).symm H.e)
  rw [List.pairwise_ofFn]
  exact fun _ _ _ => (H.R n).central (H.homog_e _) _

lemma integrate_pullR (g x) :
    H.integrate n (H.pullR (s.sub g) x) = (s.orientation g : ℂ) * H.integrate n x := by
  rw [← H.integrate_focus.proj,SHom.proj,
    ← H.reconstruct_top ((H.R n).gr.homog_proj _ x),
    H.integrate_focus.proj,map_smul,H.pullR_bouquet,
    map_smul,map_smul,H.integrate_bouquet]
  simp [mul_comm]


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Routine

omit [TopologicalSpace K]

/-- Inverse orientation line. -/
def inverseLine : RAct Γ ℂ where
  run g := (↑(s.orientation g) : ℂ)⁻¹ • .id _ _
  start _ := by simp
  step _ _ _ := by simp [mul_assoc]

/-- Dual coefficients twisted by the inverse orientation. -/
def complementary (a : RAct Γ E) : RAct Γ (E →L[ℂ] ℂ) :=
  a.dual.twist s.orientation⁻¹

lemma complementary_apply (a : RAct Γ E) (g l x) :
    s.complementary a g l x = (s.orientation g : ℂ)⁻¹ * l (a g⁻¹ x) := by
  simp [complementary,RAct.twist_run,RAct.dual_run]

lemma inverseLine_apply (g z) :
    s.inverseLine g z = (s.orientation g : ℂ)⁻¹ * z := rfl

lemma evaluation (a : RAct Γ E) (g x l) :
    s.inverseLine g (l x) = s.complementary a g l (a g x) := by
  rw [inverseLine_apply,complementary_apply,← a.step,mul_inv_cancel,a.start]

end Routine

variable (n)

/-- Integration with scalar coefficients. -/
def scalarIntegral : H.RE ℂ n →L[ℂ] ℂ :=
  (H.integrate n).comp (leftSlice (.id ℂ ℂ))

/-- Duality pairing on model spaces: cup, evaluation, integration. -/
def pairing : H.RE E n →L[ℂ] H.RE (E →L[ℂ] ℂ) n →L[ℂ] ℂ :=
  (ContinuousLinearMap.compL ℂ _ _ _ (H.scalarIntegral n)).comp
    (H.prodRE n (ContinuousLinearMap.apply ℂ ℂ))

lemma pairing_eval (x : H.RE E n) (y) :
    H.pairing n x y =
      H.scalarIntegral n (H.prodRE n (ContinuousLinearMap.apply ℂ ℂ) x y) := rfl

variable {n}

lemma scalarIntegral_tmul (z u) :
    H.scalarIntegral n (z ⊗πₜ[ℂ] u) = z * H.integrate n u := by
  simp [scalarIntegral,leftSlice_tmul]

lemma pairing_tmul (x : E) (u l v) :
    H.pairing n (x ⊗πₜ[ℂ] u) (l ⊗πₜ[ℂ] v) =
      l x * H.integrate n (u*v) := by
  rw [pairing_eval,prodRE,prodTwist_tmul,scalarIntegral_tmul]; rfl

lemma scalarIntegral_pull (g x) :
    H.scalarIntegral n (H.pullRE (s.sub g) (s.inverseLine g) x) = H.scalarIntegral n x := by
  induction x using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add => simp_all
  | tmul =>
    simp [pullRE, scalarIntegral_tmul, s.inverseLine_apply,H.integrate_pullR]
    field_simp

lemma pairing_pull (a : RAct Γ E) (g x y) :
    H.pairing n (H.pullRE (s.sub g) (a g) x)
      (H.pullRE (s.sub g) (s.complementary a g) y) = H.pairing n x y := by
  let ev : E →L[ℂ] (E →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ
  rw [pairing_eval,pairing_eval,prodRE,pullRE,pullRE,
    ← prodTwist_natural _ ev ev _ (a g) (s.complementary a g) (s.inverseLine g) (s.evaluation a g)]
  exact scalarIntegral_pull ..

lemma pairing_left (x : H.RE E n) (l v) :
    H.pairing n x (l ⊗πₜ[ℂ] v) = H.integrate n (leftSlice l x * v) := by
  induction x using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp [pairing_tmul,leftSlice_tmul]
  | add _ _ hx hy => simp [add_mul,hx,hy]

lemma pairing_right (x : E) (u y) :
    H.pairing n (x ⊗πₜ[ℂ] u) y =
      H.integrate n (u * leftSlice (ContinuousLinearMap.apply ℂ ℂ x) y) := by
  induction y using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => simp [pairing_tmul,leftSlice_tmul]
  | add _ _ hx hy => simp [mul_add,hx,hy]

variable {d : ℤ}

private lemma nd {u} (hu : (H.R n).gr.Homog d u) (h : u ≠ 0) :
    ∃ v, (H.R n).gr.Homog (2*n-d) v ∧ H.integrate n (u*v) ≠ 0 ∧ H.integrate n (v*u) ≠ 0 := by
  obtain ⟨_,_,_,p⟩ := H.polarized n
  exact (p _ fun _ => zero_lt_one).1.nondeg hu h

variable [FiniteDimensional ℂ E]

private lemma nonzero_slice {x : H.RE E n} (hx : (H.grE E n).Homog d x) (h : x ≠ 0) :
    ∃ l v, (H.R n).gr.Homog (2*n-d) v ∧
      H.integrate n (leftSlice l x * v) ≠ 0 ∧ H.integrate n (v * leftSlice l x) ≠ 0 := by
  have : ∃ l, leftSlice l x ≠ 0 := by
    by_contra! he
    exact h (leftSlice_ext fun l => (he l).trans (map_zero _).symm)
  obtain ⟨l,hl⟩ := this
  exact ⟨l,H.nd (CGrade.pres_leftSlice l hx) hl⟩

private lemma eval_surj :
    Function.Surjective (ContinuousLinearMap.apply ℂ ℂ (E := E)) := by
  intro L
  obtain ⟨x,hx⟩ := (Module.evalEquiv ℂ E).surjective
    (L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap)
  exact ⟨x,ContinuousLinearMap.ext fun l => DFunLike.congr_fun hx l.toLinearMap⟩

private lemma get {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (h : H.TightForms) {a : RAct Γ E} (ha : a.Semisimple)
    (b : RAct Γ V) (p : V →L[ℂ] H.RE E n →L[ℂ] ℂ)
    (hp : ∀ g x y, p (b g x) (H.pullRE (s.sub g) (a g) y) = p x y)
    (x) (hx : ∀ g, b g x = x)
    (y) (hy : (H.grE E n).Homog d y)
    (hxy : p x y ≠ 0) :
    ∃ z ∈ H.invarPiece s.sub a d, p x z ≠ 0 := by
  obtain ⟨t,st⟩ := H.action_tame s h a
  let pr := (H.grE E n).proj d
  let q := (p.flip.comp pr).flip
  obtain ⟨u,hu,hxu⟩ := RAct.find_fixed t (st ha) q (by
    intro g x y
    change p (b g x) (pr (H.pullRE (s.sub g) (a g) y)) = p x (pr y)
    rw [(H.pullRE_pres _ _).proj,hp]) x hx ⟨y,by
      change p x ((H.grE E n).proj d y) ≠ 0
      rwa [hy.proj_self]⟩
  exact ⟨pr u,CGrade.proj_fixedPiece _ _ (fun _ => H.pullRE_pres ..) hu _,hxu⟩

/-- Second conclusion of prop:qproduct. In the model, hence after
identification by the descent theorem. -/
theorem quotient_duality (h : H.TightForms) (a : RAct Γ E) (ha : a.Semisimple) (d : ℤ) :
    (∀ x ∈ H.invarPiece s.sub a d, x ≠ 0 →
      ∃ y ∈ H.invarPiece s.sub (s.complementary a) (2*n-d), H.pairing n x y ≠ 0) ∧
    (∀ y ∈ H.invarPiece s.sub (s.complementary a) d, y ≠ 0 →
      ∃ x ∈ H.invarPiece s.sub a (2*n-d), H.pairing n x y ≠ 0) := by
  constructor
  · intro x hx hx'
    obtain ⟨l,v,hv,p,_⟩ := H.nonzero_slice hx.1 hx'
    exact H.get s h (ha.dual.twist _) (a.tensor (H.action s))
      (H.pairing n) (H.pairing_pull s a)
      x hx.2 _ (hv.twist l) ((H.pairing_left x l v).trans_ne p)
  · intro y hy hy'
    obtain ⟨L,u,hu,_,p⟩ := H.nonzero_slice hy.1 hy'
    obtain ⟨x,rfl⟩ := eval_surj L
    exact H.get s h ha ((s.complementary a).tensor (H.action s))
      (H.pairing n).flip (fun g y x => H.pairing_pull s a g x y)
      y hy.2 _ (hu.twist x) ((H.pairing_right x u y).trans_ne p)

end OAI.NumberTheory.Langlands.Harmonic
